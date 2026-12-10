# Запуск под Windows

Python-реализация проекта Funny → JVM (каталог `funny-project`). На Windows
работает нативно, без WSL — нужны только Python и Java.

## Требования

| Компонент | Версия | Зачем |
|---|---|---|
| Python | 3.10+ | компилятор, интерпретатор, VC-бонус |
| JDK | 8+ (рекомендуется 17/21) | команды `run`/`compile`, JVM-тесты |
| `z3-solver` | pip-пакет | только бонус `verify`/`check` (VC/SMT) |

## Шаг 1. Установка инструментов

1. Python: скачайте с <https://www.python.org/downloads/windows/> (или из
   Microsoft Store). **В установщике отметьте «Add python.exe to PATH».**
2. JDK: Temurin <https://adoptium.net/> или любой другой. Проверьте:
   `java -version`.
3. Z3 (бонус): `pip install z3-solver`.

Проверка в cmd/PowerShell:

```bat
python --version
java -version
```

## Шаг 2. Команды

В каталоге `funny-project` (на Windows вместо `python3` пишется `python`;
также работает лаунчер `py`):

```bat
pip install z3-solver                                   :: только для бонуса

python -m funny interp  examples\step07\growarray.funny growarray   :: [42, 0, 0, 17]
python -m funny run     examples\step14\sqrt.funny main 17          :: 4  (через JVM!)
python -m funny compile examples\step01\good_basic.funny -o out      :: out\good_basic.class
python -m funny tac     examples\step05\good_while_basic.funny      :: трёхадресный код
python -m funny cfg     examples\step05\good_while_basic.funny      :: CFG
python -m funny vc      examples\step14\sqrt.funny                  :: условия корректности
python -m funny verify  tests\extra\sqrt_fixed.funny                :: Z3: unsat/sat
python -m funny check   tests\extra                                 :: массовая проверка

python tests\test_suite.py                                          :: все тесты
```

Вместо `python -m funny ...` можно использовать обёртку **`funny.bat`**
(лежит в корне проекта):

```bat
funny.bat run examples\step14\sqrt.funny main 17
funny.bat verify tests\extra\reverse_fixed.funny
```

## Что уже учтено для Windows

* разделитель classpath (`;` вместо `:`) выбирается автоматически
  (`os.pathsep`) — команда `run` и тесты работают без правок;
* поиск java — кросс-платформенный (`shutil.which`);
* пути к файлам — относительные, косая черта `\` или `/` — на выбор
  (Python принимает обе).

## Тесты

```bat
python tests\test_suite.py
```

13 групп тестов: негативные примеры, интерпретатор, сравнение байт-кода JVM
с интерпретатором (32 кейса), исключения времени исполнения, статусы Z3 на
sqrt/reverse/broken_reverse, эталонные дампы. Без java JVM-часть
пропускается, без z3 пропускаются VC-тесты — остальное выполняется.

## Альтернатива: WSL

Если удобнее работать в Linux-окружении — в WSL (Ubuntu) всё запускается
командами из README без изменений:

```bash
sudo apt install openjdk-21-jdk python3-pip
pip3 install z3-solver
python3 -m funny run examples/step14/sqrt.funny main 17
python3 tests/test_suite.py
```

## Если что-то не работает

* `python не является внутренней или внешней командой` — при установке не
  отметили «Add to PATH»: переустановите или используйте `py -m funny ...`;
* `Error: could not find or load main class` при `run` — нет java в PATH:
  установите JDK, переоткройте консоль;
* квадратики/кракозябры в сообщениях — смените шрифт консоли на TrueType
  (Cascadia Mono, Consolas) или выполните `chcp 65001`;
* `z3 не установлен` — бонус: `pip install z3-solver` (без него работают
  все команды, кроме `verify`/`check`).
