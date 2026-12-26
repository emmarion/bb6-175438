From L3 Require lin3e20_zone lin3e38_lvl lin3e39_inst lin3e41_tow lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e39_inst lin3e20_zone lin3e38_lvl.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation PL := lin3e38_lvl.PL.
Local Opaque lin3h22_values.amountAt lamT Z.pow.
Section Tie.
Variables (k i:nat) (d:ldat) (W:Z) (x:nat->Z) (U K h:nat) (mg:Z) (lo hi:nat).
Hypothesis Hk : (7<=k)%nat.
Hypothesis El : dlam d=lamT i.
Hypothesis Ek : dkap d=kapT k i.
Hypothesis Ep : dP d=PL k (S i).
Hypothesis R : rowRect d W x U K.
Hypothesis Mg : 1<=mg<=40.
Hypothesis Lo : (Pnx (dP d)+39<=lo)%nat.
Lemma p128 : (128<=dP d)%nat.
Proof. pose proof (proj1 (proj1 (proj1 (proj2 R)))) as S9. clear - S9. lia. Qed.
End Tie.
