# -*- coding: utf-8 -*-
"""
Поиск и удаление файлов, которыми не пользовались давно.
Запуск: python find_old_files.py   (нужен Python 3 для Windows, больше ничего ставить не надо)
"""
import csv
import ctypes
import json
import os
import queue
import re
import stat
import subprocess
import threading
import time
import tkinter as tk
from tkinter import filedialog, messagebox, ttk

MAX_ROWS_SHOWN = 10000  # сколько самых крупных файлов показывать в таблице

SYSTEM_PATHS = [
    r"\windows", r"\program files", r"\program files (x86)", r"\programdata",
    r"\$recycle.bin", r"\system volume information", r"\recovery",
]
SYSTEM_NAMES = {"appdata", "$recycle.bin", "system volume information"}

OTHER = "Прочее"
TYPE_CATEGORIES = {
    "Видео": (".mp4", ".mkv", ".avi", ".mov", ".wmv", ".flv", ".webm", ".m4v", ".mpg", ".mpeg"),
    "Изображения": (".jpg", ".jpeg", ".png", ".gif", ".bmp", ".tif", ".tiff", ".webp", ".heic",
                    ".psd", ".raw", ".svg"),
    "Аудио": (".mp3", ".wav", ".flac", ".aac", ".ogg", ".m4a", ".wma"),
    "Документы": (".doc", ".docx", ".xls", ".xlsx", ".ppt", ".pptx", ".pdf", ".txt", ".rtf",
                  ".odt", ".csv", ".md"),
    "Архивы и образы": (".zip", ".rar", ".7z", ".tar", ".gz", ".iso", ".img"),
    "Программы": (".exe", ".msi", ".apk"),
    OTHER: (),
}
EXT_TO_CAT = {ext: cat for cat, exts in TYPE_CATEGORIES.items() for ext in exts}

BLUE = "#1a73e8"
EXCL_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exclusions.json")


# ---------- удаление в корзину (стандартная функция Windows, без доп. библиотек) ----------
class SHFILEOPSTRUCTW(ctypes.Structure):
    _pack_ = 1 if ctypes.sizeof(ctypes.c_void_p) == 4 else 8
    _fields_ = [
        ("hwnd", ctypes.c_void_p),
        ("wFunc", ctypes.c_uint),
        ("pFrom", ctypes.c_void_p),
        ("pTo", ctypes.c_void_p),
        ("fFlags", ctypes.c_ushort),
        ("fAnyOperationsAborted", ctypes.c_int),
        ("hNameMappings", ctypes.c_void_p),
        ("lpszProgressTitle", ctypes.c_void_p),
    ]


def move_to_recycle_bin(path):
    """Перемещает файл в корзину. Возвращает True, если файла больше нет."""
    buf = ctypes.create_unicode_buffer(path, len(path) + 2)  # двойной нулевой символ в конце
    op = SHFILEOPSTRUCTW()
    op.wFunc = 3  # FO_DELETE
    op.pFrom = ctypes.addressof(buf)
    op.fFlags = 0x0040 | 0x0004 | 0x0400  # ALLOWUNDO | SILENT | NOERRORUI
    ctypes.windll.shell32.SHFileOperationW(ctypes.byref(op))
    return not os.path.exists(path)


def delete_forever(path):
    try:
        os.remove(path)
    except PermissionError:
        os.chmod(path, stat.S_IWRITE)  # снимаем «только чтение»
        os.remove(path)
    return True


def fmt_size(n):
    for unit in ("Б", "КБ", "МБ", "ГБ", "ТБ"):
        if n < 1024 or unit == "ТБ":
            return f"{n:.0f} {unit}" if unit == "Б" else f"{n:.1f} {unit}"
        n /= 1024


def fmt_time(ts):
    return time.strftime("%Y-%m-%d %H:%M", time.localtime(ts))


def last_access_disabled():
    """Проверяет, отключена ли в Windows запись времени последнего доступа."""
    try:
        out = subprocess.run(
            ["fsutil", "behavior", "query", "disablelastaccess"],
            capture_output=True, text=True, timeout=5,
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
        ).stdout
        m = re.search(r"=\s*(\d)", out)
        return bool(m) and m.group(1) in ("1", "3")
    except Exception:
        return False


def make_checkbox_image(checked):
    """Рисует квадратик: пустой или синий с белой галочкой."""
    img = tk.PhotoImage(width=18, height=18)
    border = BLUE if checked else "#707070"
    img.put(border, to=(1, 1, 17, 2))
    img.put(border, to=(1, 16, 17, 17))
    img.put(border, to=(1, 1, 2, 17))
    img.put(border, to=(16, 1, 17, 17))
    if checked:
        img.put(BLUE, to=(2, 2, 16, 16))
        for x, y in ((4, 8), (5, 9), (6, 10), (7, 11), (8, 10), (9, 9),
                     (10, 8), (11, 7), (12, 6), (13, 5)):
            img.put("white", to=(x, y, x + 2, y + 2))
    else:
        img.put("white", to=(2, 2, 16, 16))
    return img


def is_folder_pattern(text):
    """Если исключение похоже на путь к папке (C:\\... или D:/...), оно считается папкой."""
    return bool(re.match(r"^[a-zA-Z]:[\\/]", text))


class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("Поиск и удаление неиспользуемых файлов")
        self.geometry("1150x780")
        self.q = queue.Queue()
        self.stop_flag = threading.Event()
        self.results = []        # все найденные файлы: (путь, использован, изменён, размер)
        self.scanning = False
        self.scan_note = ""
        # состояние таблицы
        self.checked = set()     # выбранные файлы (iid = путь)
        self.order = []          # пути в порядке отображения
        self.index = {}          # путь -> номер строки
        self.item_data = {}      # путь -> кортеж с данными
        self.visible_all = []    # все файлы, подходящие под фильтры (для CSV)
        self.anchor = None
        self.dragging = False
        self.drag_last = None
        self.exclusions = self._load_exclusions()
        self.img_off = make_checkbox_image(False)
        self.img_on = make_checkbox_image(True)
        self._build_ui()
        self._refresh_excl_list()

    # ---------- интерфейс ----------
    def _build_ui(self):
        style = ttk.Style()
        style.configure("Treeview", rowheight=22)
        style.configure("Danger.TButton", foreground="#b00020")

        self.nb = ttk.Notebook(self)
        self.nb.pack(fill="both", expand=True)
        self.tab_search = ttk.Frame(self.nb)
        self.tab_excl = ttk.Frame(self.nb)
        self.nb.add(self.tab_search, text="Поиск и удаление")
        self.nb.add(self.tab_excl, text="Исключения")
        self._build_search_tab(self.tab_search)
        self._build_exclusions_tab(self.tab_excl)

    def _build_search_tab(self, main):
        top = ttk.Frame(main, padding=8)
        top.pack(fill="x")

        ttk.Label(top, text="Диски:").grid(row=0, column=0, sticky="w")
        self.drive_vars = {}
        col = 1
        for letter in "CDEFGHIJKL":
            if os.path.exists(f"{letter}:\\"):
                v = tk.BooleanVar(value=letter in "CD")
                ttk.Checkbutton(top, text=f"{letter}:", variable=v).grid(row=0, column=col, padx=3)
                self.drive_vars[letter] = v
                col += 1

        ttk.Label(top, text="Не открывались дней:").grid(row=1, column=0, sticky="w", pady=4)
        self.days = tk.StringVar(value="30")
        ttk.Entry(top, textvariable=self.days, width=6).grid(row=1, column=1, sticky="w")

        ttk.Label(top, text="Мин. размер, МБ:").grid(row=1, column=2, columnspan=2, sticky="e")
        self.minsize = tk.StringVar(value="1")
        ttk.Entry(top, textvariable=self.minsize, width=6).grid(row=1, column=4, sticky="w")

        self.skip_sys = tk.BooleanVar(value=True)
        ttk.Checkbutton(top, text="Пропускать системные папки (Windows, Program Files, AppData...)",
                        variable=self.skip_sys).grid(row=2, column=0, columnspan=10, sticky="w")

        # --- типы файлов ---
        types = ttk.LabelFrame(
            main, text=" Типы файлов (в списке показываются и удаляются только отмеченные типы) ",
            padding=6)
        types.pack(fill="x", padx=8, pady=4)
        self.type_vars = {}
        for i, cat in enumerate(TYPE_CATEGORIES):
            v = tk.BooleanVar(value=True)
            exts = TYPE_CATEGORIES[cat]
            hint = f" ({', '.join(exts[:3])}…)" if exts else " (всё остальное)"
            ttk.Checkbutton(types, text=cat + hint, variable=v,
                            command=self.refresh_tree).grid(row=i // 4, column=i % 4,
                                                            sticky="w", padx=6, pady=1)
            self.type_vars[cat] = v
        ttk.Label(types, text="Свои расширения (тоже показывать), например: .tmp .log .bak").grid(
            row=2, column=0, columnspan=2, sticky="w", pady=(6, 0), padx=6)
        self.custom_ext = tk.StringVar()
        ent = ttk.Entry(types, textvariable=self.custom_ext, width=30)
        ent.grid(row=2, column=2, sticky="w", pady=(6, 0))
        ent.bind("<Return>", lambda e: self.refresh_tree())
        ent.bind("<FocusOut>", lambda e: self.refresh_tree())
        ttk.Button(types, text="Применить", command=self.refresh_tree).grid(
            row=2, column=3, sticky="w", pady=(6, 0))

        # --- кнопки ---
        btns = ttk.Frame(main, padding=(8, 4))
        btns.pack(fill="x")
        self.btn_scan = ttk.Button(btns, text="Сканировать", command=self.start_scan)
        self.btn_scan.pack(side="left")
        self.btn_stop = ttk.Button(btns, text="Стоп", command=self.stop_scan, state="disabled")
        self.btn_stop.pack(side="left", padx=4)
        ttk.Button(btns, text="Выбрать все", command=self.select_all).pack(side="left", padx=(12, 0))
        ttk.Button(btns, text="Снять выбор", command=self.clear_selection).pack(side="left", padx=4)
        ttk.Button(btns, text="Открыть папку файла", command=self.open_current).pack(side="left", padx=4)
        ttk.Button(btns, text="Сохранить в CSV", command=self.save_csv).pack(side="left")

        self.use_trash = tk.BooleanVar(value=True)
        ttk.Button(btns, text="Удалить выбранные", style="Danger.TButton",
                   command=self.delete_selected).pack(side="right")
        ttk.Checkbutton(btns, text="Удалять в корзину (можно восстановить)",
                        variable=self.use_trash).pack(side="right", padx=8)

        self.status = tk.StringVar(value="Выберите диски и нажмите «Сканировать».")
        ttk.Label(main, textvariable=self.status, padding=(8, 2)).pack(fill="x")
        self.sel_info = tk.StringVar(value="Выбрано: 0 файлов")
        ttk.Label(main, textvariable=self.sel_info, padding=(8, 0), foreground=BLUE).pack(fill="x")

        if last_access_disabled():
            ttk.Label(
                main, foreground="#b00020", padding=(8, 0), wraplength=1100,
                text="Внимание: в вашей Windows отключена запись времени последнего открытия файлов, "
                     "поэтому результаты могут быть неточными (будет учитываться дата изменения). "
                     "Чтобы включить, выполните в командной строке от администратора: "
                     "fsutil behavior set disablelastaccess 0 — это поможет только для будущих открытий.",
            ).pack(fill="x")

        # --- таблица ---
        cols = ("path", "used", "modified", "size")
        frame = ttk.Frame(main, padding=8)
        frame.pack(fill="both", expand=True)
        self.tree = ttk.Treeview(frame, columns=cols, show=("tree", "headings"), selectmode="none")
        self.tree.heading("#0", text="Выбор", command=self.toggle_all)
        self.tree.column("#0", width=60, stretch=False, anchor="center")
        for c, title, w in (("path", "Расположение", 700), ("used", "Последнее открытие", 140),
                            ("modified", "Изменён", 140), ("size", "Размер", 90)):
            self.tree.heading(c, text=title)
            self.tree.column(c, width=w, anchor="w" if c == "path" else "e")
        self.tree.tag_configure("checked", background="#dbeafe")
        sb = ttk.Scrollbar(frame, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=sb.set)
        self.tree.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")

        self.tree.bind("<Button-1>", self.on_press)
        self.tree.bind("<B1-Motion>", self.on_motion)
        self.tree.bind("<ButtonRelease-1>", self.on_release)
        self.tree.bind("<Double-1>", self.on_double)
        self.tree.bind("<Control-a>", lambda e: (self.select_all(), "break")[1])
        self.tree.bind("<Control-A>", lambda e: (self.select_all(), "break")[1])

    def _build_exclusions_tab(self, tab):
        box = ttk.Frame(tab, padding=12)
        box.pack(fill="both", expand=True)
        ttk.Label(
            box, wraplength=1050, justify="left",
            text="Файлы, подходящие под исключения, не показываются в списке и не могут быть удалены.\n\n"
                 "• Слово или часть названия (например: dota) — защищает любой файл, у которого это слово "
                 "есть где угодно в пути: и в имени файла, и в названии любой папки выше. "
                 "Регистр не важен: dota найдёт и «Dota 2 beta», и «DOTA_config.cfg».\n"
                 "• Папка целиком — кнопка «Добавить папку…» или путь вида D:\\Steam\\steamapps\\common\\Dota 2 beta. "
                 "Защищает всё, что лежит внутри этой папки.",
        ).pack(fill="x", pady=(0, 10))

        row = ttk.Frame(box)
        row.pack(fill="x")
        self.excl_entry = tk.StringVar()
        e = ttk.Entry(row, textvariable=self.excl_entry, width=45)
        e.pack(side="left")
        e.bind("<Return>", lambda ev: self.add_exclusion())
        ttk.Button(row, text="Добавить", command=self.add_exclusion).pack(side="left", padx=6)
        ttk.Button(row, text="Добавить папку…", command=self.add_exclusion_folder).pack(side="left")

        lf = ttk.Frame(box)
        lf.pack(fill="both", expand=True, pady=10)
        self.excl_list = tk.Listbox(lf, selectmode="extended", activestyle="none", font=("Segoe UI", 10))
        sb = ttk.Scrollbar(lf, orient="vertical", command=self.excl_list.yview)
        self.excl_list.configure(yscrollcommand=sb.set)
        self.excl_list.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")

        row2 = ttk.Frame(box)
        row2.pack(fill="x")
        ttk.Button(row2, text="Убрать выбранные из исключений", command=self.remove_exclusions).pack(side="left")
        ttk.Button(row2, text="Очистить список", command=self.clear_exclusions).pack(side="left", padx=6)
        self.excl_info = tk.StringVar()
        ttk.Label(row2, textvariable=self.excl_info, foreground=BLUE).pack(side="right")

    # ---------- исключения ----------
    def _load_exclusions(self):
        try:
            with open(EXCL_FILE, encoding="utf-8") as f:
                data = json.load(f)
            return [str(x) for x in data if str(x).strip()]
        except Exception:
            return []

    def _save_exclusions(self):
        try:
            with open(EXCL_FILE, "w", encoding="utf-8") as f:
                json.dump(self.exclusions, f, ensure_ascii=False, indent=2)
        except OSError:
            pass  # не страшно: исключения просто не запомнятся до следующего запуска

    def _refresh_excl_list(self):
        self.excl_list.delete(0, "end")
        for p in self.exclusions:
            self.excl_list.insert("end", ("📁 " if is_folder_pattern(p) else "🔎 ") + p)
        self.nb.tab(self.tab_excl, text=f"Исключения ({len(self.exclusions)})")

    def _excl_changed(self):
        self._save_exclusions()
        self._refresh_excl_list()
        self.refresh_tree()

    def _add_exclusion_text(self, text):
        text = text.strip().strip('"')
        if not text:
            return
        if is_folder_pattern(text):
            text = os.path.normpath(text.replace("/", "\\"))
        if text.lower() in (x.lower() for x in self.exclusions):
            return
        self.exclusions.append(text)
        self._excl_changed()

    def add_exclusion(self):
        self._add_exclusion_text(self.excl_entry.get())
        self.excl_entry.set("")

    def add_exclusion_folder(self):
        folder = filedialog.askdirectory(title="Выберите папку, которую нужно защитить")
        if folder:
            self._add_exclusion_text(os.path.normpath(folder))

    def remove_exclusions(self):
        sel = set(self.excl_list.curselection())
        if not sel:
            return
        self.exclusions = [p for i, p in enumerate(self.exclusions) if i not in sel]
        self._excl_changed()

    def clear_exclusions(self):
        if self.exclusions and messagebox.askyesno(
                "Очистить исключения", "Убрать все исключения? Защищённые файлы снова появятся в списке."):
            self.exclusions = []
            self._excl_changed()

    def _compiled_exclusions(self):
        words, folders = [], []
        for p in self.exclusions:
            if is_folder_pattern(p):
                folders.append(os.path.normpath(p.replace("/", "\\")).lower().rstrip("\\") + "\\")
            else:
                words.append(p.lower())
        return words, folders

    @staticmethod
    def _is_excluded(path, words, folders):
        low = path.lower()
        if any(w in low for w in words):
            return True
        return any(low.startswith(f) for f in folders)

    # ---------- выбор файлов ----------
    def _set_checked(self, new):
        for iid in self.checked - new:
            if self.tree.exists(iid):
                self.tree.item(iid, image=self.img_off, tags=())
        for iid in new - self.checked:
            if self.tree.exists(iid):
                self.tree.item(iid, image=self.img_on, tags=("checked",))
        self.checked = new
        self._update_info()

    def _toggle(self, iid):
        new = set(self.checked)
        new.symmetric_difference_update({iid})
        self._set_checked(new)

    def _select_range(self, a, b, base):
        i, j = sorted((self.index[a], self.index[b]))
        self._set_checked(set(base) | set(self.order[i:j + 1]))

    def select_all(self):
        self._set_checked(set(self.order))

    def clear_selection(self):
        self._set_checked(set())

    def toggle_all(self):
        if self.order and len(self.checked) == len(self.order):
            self.clear_selection()
        else:
            self.select_all()

    def _update_info(self):
        total = sum(self.item_data[p][3] for p in self.checked if p in self.item_data)
        self.sel_info.set(f"Выбрано: {len(self.checked)} файлов, общий размер {fmt_size(total)}")

    # ---------- мышь ----------
    def on_press(self, e):
        region = self.tree.identify_region(e.x, e.y)
        if region not in ("tree", "cell"):
            return None  # заголовки и границы столбцов работают как обычно
        self.tree.focus_set()
        iid = self.tree.identify_row(e.y)
        if not iid:
            return "break"
        col = self.tree.identify_column(e.x)
        ctrl, shift = bool(e.state & 0x4), bool(e.state & 0x1)
        self.dragging = False
        if col == "#0" or ctrl:
            self._toggle(iid)          # клик по квадратику или Ctrl+клик
            self.anchor = iid
        elif shift and self.anchor in self.index:
            self._select_range(self.anchor, iid, set())
        else:
            self._set_checked({iid})   # обычный клик; с зажатой кнопкой можно «протянуть» выделение
            self.anchor = iid
            self.drag_last = iid
            self.dragging = True
        return "break"

    def on_motion(self, e):
        if not self.dragging or self.anchor not in self.index:
            return
        h = self.tree.winfo_height()
        if e.y > h - 3:
            self.tree.yview_scroll(1, "units")
            iid = self.tree.identify_row(h - 6)
        elif e.y < 28:
            self.tree.yview_scroll(-1, "units")
            iid = self.tree.identify_row(32)
        else:
            iid = self.tree.identify_row(e.y)
        if iid and iid != self.drag_last:
            self.drag_last = iid
            self._select_range(self.anchor, iid, set())

    def on_release(self, e):
        self.dragging = False

    def on_double(self, e):
        if self.tree.identify_region(e.x, e.y) not in ("tree", "cell"):
            return None
        if self.tree.identify_column(e.x) == "#0":
            return self.on_press(e)
        iid = self.tree.identify_row(e.y)
        if iid:
            self.open_in_explorer(iid)
        return "break"

    # ---------- фильтры: типы файлов и исключения ----------
    def _custom_exts(self):
        exts = set()
        for p in re.split(r"[,\s;]+", self.custom_ext.get().strip().lower()):
            if p:
                exts.add(p if p.startswith(".") else "." + p)
        return exts

    def _passes(self, path, custom):
        ext = os.path.splitext(path)[1].lower()
        if ext in custom:
            return True
        return self.type_vars[EXT_TO_CAT.get(ext, OTHER)].get()

    def refresh_tree(self):
        """Перестраивает таблицу по типам и исключениям. Скрытые файлы теряют отметку."""
        if self.scanning:
            return
        custom = self._custom_exts()
        words, folders = self._compiled_exclusions()
        by_type = [r for r in self.results if self._passes(r[0], custom)]
        self.visible_all = [r for r in by_type if not self._is_excluded(r[0], words, folders)]
        hidden_by_excl = len(by_type) - len(self.visible_all)
        shown = self.visible_all[:MAX_ROWS_SHOWN]
        self.tree.delete(*self.tree.get_children())
        self.order, self.index, self.item_data = [], {}, {}
        keep = set()
        for i, r in enumerate(shown):
            path, used, mod, size = r
            on = path in self.checked
            self.tree.insert("", "end", iid=path, text="",
                             image=self.img_on if on else self.img_off,
                             tags=("checked",) if on else (),
                             values=(path, fmt_time(used), fmt_time(mod), fmt_size(size)))
            self.order.append(path)
            self.index[path] = i
            self.item_data[path] = r
            if on:
                keep.add(path)
        self.checked = keep
        if self.anchor not in self.index:
            self.anchor = None
        total = sum(r[3] for r in self.visible_all)
        extra = (f", показаны {MAX_ROWS_SHOWN} крупнейших"
                 if len(self.visible_all) > MAX_ROWS_SHOWN else "")
        prot = f" Скрыто исключениями: {hidden_by_excl}." if hidden_by_excl else ""
        if self.scan_note:
            self.status.set(f"{self.scan_note} В списке: {len(self.visible_all)} файлов, "
                            f"{fmt_size(total)}{extra}.{prot}")
        self.excl_info.set(f"Сейчас защищено файлов из найденных: {hidden_by_excl}" if self.results else "")
        self._update_info()

    # ---------- сканирование ----------
    def start_scan(self):
        drives = [l for l, v in self.drive_vars.items() if v.get()]
        if not drives:
            messagebox.showwarning("Нет дисков", "Отметьте хотя бы один диск.")
            return
        try:
            days = float(self.days.get().replace(",", "."))
            min_mb = float(self.minsize.get().replace(",", "."))
        except ValueError:
            messagebox.showwarning("Ошибка", "Дни и размер должны быть числами.")
            return
        self.tree.delete(*self.tree.get_children())
        self.order, self.index, self.item_data = [], {}, {}
        self.checked = set()
        self.anchor = None
        self._update_info()
        self.results = []
        self.scan_note = ""
        self.stop_flag.clear()
        self.scanning = True
        self.btn_scan.config(state="disabled")
        self.btn_stop.config(state="normal")
        threading.Thread(
            target=self._scan,
            args=(drives, days * 86400, int(min_mb * 1024 * 1024), self.skip_sys.get()),
            daemon=True,
        ).start()
        self.after(150, self._poll)

    def stop_scan(self):
        self.stop_flag.set()

    def _scan(self, drives, age_sec, min_bytes, skip_sys):
        limit = time.time() - age_sec
        checked = 0
        for letter in drives:
            stack = [f"{letter}:\\"]
            while stack and not self.stop_flag.is_set():
                folder = stack.pop()
                low = folder.lower()[2:].rstrip("\\")
                if skip_sys and any(low == p or low.startswith(p + "\\") for p in SYSTEM_PATHS):
                    continue
                try:
                    with os.scandir(folder) as it:
                        for e in it:
                            try:
                                if e.is_symlink():
                                    continue
                                if e.is_dir(follow_symlinks=False):
                                    if skip_sys and e.name.lower() in SYSTEM_NAMES:
                                        continue
                                    stack.append(e.path)
                                elif e.is_file(follow_symlinks=False):
                                    st = e.stat(follow_symlinks=False)
                                    checked += 1
                                    used = max(st.st_atime, st.st_mtime)
                                    if used < limit and st.st_size >= min_bytes:
                                        self.q.put(("file", e.path, used, st.st_mtime, st.st_size))
                                    if checked % 2000 == 0:
                                        self.q.put(("progress", checked, folder))
                            except OSError:
                                continue
                except (PermissionError, OSError):
                    continue
        self.q.put(("done", checked))

    def _poll(self):
        done = False
        try:
            while True:
                msg = self.q.get_nowait()
                if msg[0] == "file":
                    self.results.append(msg[1:])
                elif msg[0] == "progress":
                    self.status.set(f"Проверено файлов: {msg[1]:,}. Найдено: {len(self.results):,}. "
                                    f"Сейчас: {msg[2][:80]}".replace(",", " "))
                elif msg[0] == "done":
                    done = True
                    self._finish(msg[1])
        except queue.Empty:
            pass
        if not done:
            self.after(150, self._poll)

    def _finish(self, checked):
        self.scanning = False
        self.btn_scan.config(state="normal")
        self.btn_stop.config(state="disabled")
        self.results.sort(key=lambda r: r[3], reverse=True)
        stopped = " (остановлено)" if self.stop_flag.is_set() else ""
        self.scan_note = (f"Готово{stopped}: проверено {checked:,} файлов, "
                          f"найдено {len(self.results):,}.").replace(",", " ")
        self.refresh_tree()

    # ---------- действия ----------
    def open_in_explorer(self, path):
        try:
            subprocess.Popen(f'explorer /select,"{path}"')
        except Exception as ex:
            messagebox.showerror("Ошибка", str(ex))

    def open_current(self):
        path = self.anchor
        if path is None and self.checked:
            path = next(p for p in self.order if p in self.checked)
        if path:
            self.open_in_explorer(path)
        else:
            messagebox.showinfo("Подсказка", "Сначала щёлкните по файлу в списке.")

    def delete_selected(self):
        if self.scanning:
            messagebox.showinfo("Подождите", "Дождитесь окончания сканирования или нажмите «Стоп».")
            return
        # страховка: исключённые файлы не удаляются ни при каких условиях
        words, folders = self._compiled_exclusions()
        paths = [p for p in self.order
                 if p in self.checked and not self._is_excluded(p, words, folders)]
        if not paths:
            messagebox.showinfo("Ничего не выбрано", "Отметьте файлы, которые нужно удалить.")
            return
        trash = self.use_trash.get()
        total = sum(self.item_data[p][3] for p in paths)
        text = ("Точно ли вы собираетесь удалить выбранные файлы?\n\n"
                f"Файлов: {len(paths)}, общий размер: {fmt_size(total)}\n"
                + ("Файлы будут перемещены в корзину." if trash
                   else "Файлы будут удалены БЕЗ возможности восстановления!"))
        if not messagebox.askyesno("Подтверждение удаления", text, icon="warning",
                                   default=messagebox.NO):
            return

        deleted, failed = set(), []
        for n, p in enumerate(paths, 1):
            try:
                if not os.path.exists(p):
                    ok = True
                elif trash:
                    ok = move_to_recycle_bin(p)
                else:
                    ok = delete_forever(p)
                if ok:
                    deleted.add(p)
                else:
                    failed.append((p, "не удалось удалить (файл занят или нет доступа)"))
            except Exception as ex:
                failed.append((p, str(ex)))
            if n % 20 == 0:
                self.status.set(f"Удаление: {n} из {len(paths)}...")
                self.update()

        freed = sum(self.item_data[p][3] for p in deleted)
        self.results = [r for r in self.results if r[0] not in deleted]
        self.checked -= deleted
        self.refresh_tree()

        msg = f"Удалено файлов: {len(deleted)} (освобождено {fmt_size(freed)})."
        if failed:
            msg += f"\n\nНе удалось удалить: {len(failed)}\n"
            msg += "\n".join(f"• {p}\n   {why}" for p, why in failed[:8])
            if len(failed) > 8:
                msg += f"\n... и ещё {len(failed) - 8}"
            messagebox.showwarning("Готово, но есть ошибки", msg)
        else:
            messagebox.showinfo("Готово", msg)

    def save_csv(self):
        if not self.visible_all:
            messagebox.showinfo("Пусто", "Сначала выполните сканирование.")
            return
        fn = filedialog.asksaveasfilename(defaultextension=".csv", filetypes=[("CSV", "*.csv")],
                                          initialfile="old_files.csv")
        if not fn:
            return
        with open(fn, "w", newline="", encoding="utf-8-sig") as f:
            w = csv.writer(f, delimiter=";")
            w.writerow(["Путь", "Последнее открытие", "Изменён", "Размер, байт"])
            for path, used, mod, size in self.visible_all:
                w.writerow([path, fmt_time(used), fmt_time(mod), size])
        messagebox.showinfo("Готово", f"Сохранено: {fn}")


if __name__ == "__main__":
    App().mainloop()
