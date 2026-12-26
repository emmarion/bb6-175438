From L3 Require lin3e20_zone lin3e41_tow lin3w03_size lin3x14_guard.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e20_zone.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3x14_guard.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma all_cons mg P f f' d r u m v ws fs : dP d=P -> free2G mg d r u m v f f' -> lin3w03_size.rowsAll2 (mg+1) (Pnx P) f' ws fs ->
 lin3w03_size.rowsAll2 mg P f ((d,r,u,m,v)::ws) (f'::fs).
Proof. intros <- (A & B) R. cbn [lin3w03_size.rowsAll2]. exact (conj eq_refl (conj A (conj B R))). Qed.
