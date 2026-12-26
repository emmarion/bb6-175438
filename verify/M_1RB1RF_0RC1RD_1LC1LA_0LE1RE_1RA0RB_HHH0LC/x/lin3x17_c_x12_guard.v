From L3 Require lin3e38_lvl lin3e39_inst lin3e41_tow lin3f27_link lin3i38_kept lin3i41_prices lin3i42_link lin3i43_slots lin3x17_c_i41_prices lin3x17_c_i43_slots lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e39_inst lin3e38_lvl.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation PL := lin3e38_lvl.PL.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation FE := lin3f27_link.FE.
Unset Lia Cache.
Unset Nia Cache.
Section Coord.
Variables (k i:nat) (d:ldat) (W:Z) (x:nat->Z) (h q:nat).
Hypothesis Hk : (7<=k)%nat.
Hypothesis El : dlam d=lamT i.
Hypothesis Ek : dkap d=kapT k i.
Hypothesis Ep : dP d=PL k (S i).
Hypothesis R : rowRect d W x (8+4*h+q) (5+2*h).
Local Notation r := (x 0%nat).
Lemma slot_any : (q<=3)%nat -> botOKG (dP d) (FE,3%nat) (cutFields d r h q).
Proof.
 intro Q. destruct (Nat.eq_dec q 0) as [E|N0].
 { rewrite E in R |- *. rewrite lin3i41_prices.fields_none. split;[|exact I].
   exact (lin3x17_c_i41_prices.guard_none d W x _ _ R (lin3i43_slots.coord_res k d i Hk El Ek) (lin3i43_slots.coord_mod k d i Ep) h ltac:(lia) ltac:(lia)). }
 destruct (Nat.eq_dec q 1) as [E|N1].
 { rewrite E in R |- *. exact (proj1 (lin3x17_c_i43_slots.slot_fee k d W x _ _ i h Hk El Ek Ep R ltac:(lia) ltac:(lia))). }
 destruct (Nat.eq_dec q 2) as [E|N2].
 { rewrite E in R |- *. exact (lin3x17_c_i43_slots.slot_word k d W x _ _ i h Hk El Ek Ep R ltac:(lia) ltac:(lia)). }
 assert (E:q=3%nat) by lia. rewrite E in R |- *. exact (lin3x17_c_i43_slots.slot_pair k d W x _ _ i h Hk El Ek Ep R ltac:(lia) ltac:(lia)).
Qed.
End Coord.
