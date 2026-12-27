import Ground.Union
import Ground.RowData
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1200000
def db (i : ℕ) : Masks :=
  (if i < 26 then (if i < 13 then (if i < 6 then (if i < 3 then (if i < 1 then masks0 else (if i < 2 then masks1 else masks2)) else (if i < 4 then masks3 else (if i < 5 then masks4 else masks5))) else (if i < 9 then (if i < 7 then masks6 else (if i < 8 then masks7 else masks8)) else (if i < 11 then (if i < 10 then masks9 else masks10) else (if i < 12 then masks11 else masks12)))) else (if i < 19 then (if i < 16 then (if i < 14 then masks13 else (if i < 15 then masks14 else masks15)) else (if i < 17 then masks16 else (if i < 18 then masks17 else masks18))) else (if i < 22 then (if i < 20 then masks19 else (if i < 21 then masks20 else masks21)) else (if i < 24 then (if i < 23 then masks22 else masks23) else (if i < 25 then masks24 else masks25))))) else (if i < 39 then (if i < 32 then (if i < 29 then (if i < 27 then masks26 else (if i < 28 then masks27 else masks28)) else (if i < 30 then masks29 else (if i < 31 then masks30 else masks31))) else (if i < 35 then (if i < 33 then masks32 else (if i < 34 then masks33 else masks34)) else (if i < 37 then (if i < 36 then masks35 else masks36) else (if i < 38 then masks37 else masks38)))) else (if i < 46 then (if i < 42 then (if i < 40 then masks39 else (if i < 41 then masks40 else masks41)) else (if i < 44 then (if i < 43 then masks42 else masks43) else (if i < 45 then masks44 else masks45))) else (if i < 49 then (if i < 47 then masks46 else (if i < 48 then masks47 else masks48)) else (if i < 51 then (if i < 50 then masks49 else masks50) else (if i < 52 then masks51 else masks52))))))
theorem db_ok : RowsOK db := by
  have h : ∀ r : Fin 53, GoodRow (base r) (db r) := by
    intro r
    fin_cases r
    · exact good0
    · exact good1
    · exact good2
    · exact good3
    · exact good4
    · exact good5
    · exact good6
    · exact good7
    · exact good8
    · exact good9
    · exact good10
    · exact good11
    · exact good12
    · exact good13
    · exact good14
    · exact good15
    · exact good16
    · exact good17
    · exact good18
    · exact good19
    · exact good20
    · exact good21
    · exact good22
    · exact good23
    · exact good24
    · exact good25
    · exact good26
    · exact good27
    · exact good28
    · exact good29
    · exact good30
    · exact good31
    · exact good32
    · exact good33
    · exact good34
    · exact good35
    · exact good36
    · exact good37
    · exact good38
    · exact good39
    · exact good40
    · exact good41
    · exact good42
    · exact good43
    · exact good44
    · exact good45
    · exact good46
    · exact good47
    · exact good48
    · exact good49
    · exact good50
    · exact good51
    · exact good52
  exact fun i e => h ⟨i,e⟩
end Ground.Star
