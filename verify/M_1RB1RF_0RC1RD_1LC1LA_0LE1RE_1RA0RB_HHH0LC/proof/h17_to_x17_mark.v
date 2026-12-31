(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import landing e221_to_e308_gate e237_to_xx0_contact e311_to_e525_entry e37_to_e127_toti
 e39_to_w48_pow e495_to_e498_short e89_to_e701_range.
Unset Lia Cache. Unset Nia Cache.

Module lin3h17_limit.
Import lin3e227_relay lin3e27_geo lin3e38_k2 lin3e92_inv lin3h14_line lin3h17_e546_gate.
Local Open Scope Z_scope.
Lemma seed_scale ka : (3<=ka)%nat -> startMass false ka=16336*startMass true ka.
Proof.
 intro K. unfold startMass.
 change (vL lam2 (kap2K ka) (balanceAt ka (9+3) (S 0))=16336*vL lam2 (kap2K ka) (balanceAt ka 9 0)).
 apply shift_mass;[lia|unfold expOK;lia].
Qed.
End lin3h17_limit.

Module lin3h32_line.
Import lin3e41_tow lin3e27_geo lin3e525_tick.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Notation cfL := lin3e555_order.gainAt.
Section RowLine.
Variable e : ldat.
Variable W : Z.
Local Notation P := (dP e).
Local Notation l := (dlam e).
Local Notation kp := (dkap e).
Definition massG (c v:Z) : Prop := vL l kp v=c*W.
Definition okG (v:Z) : Prop := dlo e<=v<=dM e /\ Lands P v.
End RowLine.
End lin3h32_line.
