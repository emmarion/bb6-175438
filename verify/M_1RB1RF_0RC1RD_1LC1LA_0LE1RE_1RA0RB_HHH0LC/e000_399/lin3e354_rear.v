From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3r20_round lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e38_sz lin3e223_place lin3e224_guard lin3e225_short lin3e196_born lin3e225_resume lin3e353_cancel lin3e218_return lin3e218_zero lin3e218_limit lin3e354_birth lin3e353_low lin3e38_fin lin3e38_lvl lin3e39_inst lin3e39_sz.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma after_fee z V h c g :
 let p:=S z in let b:=residue0 z V h in
 birth_cost p c -> 0<b -> Z.of_nat g=(Z.of_nat b-chargeChild p c)%Z ->
 (Z.of_nat g mod 4=Z.of_nat h mod 4)%Z.
Proof.
 intros p b C B G.
 rewrite (child_fee_exact p c ltac:(unfold p;lia) C) in G.
 pose proof (cancel_cells p ltac:(unfold p;lia)) as E.
 assert (A:(lin3e190_merge.bias [] (S p) tE= -4*Z.of_nat (S p)-8)%Z).
 { unfold lin3e190_merge.bias,lin3e190_merge.normal. cbn [baseF tlen tc length]. lia. }
 unfold b,residue0,free0 in B,G. change (width0 z) with (S p) in B,G.
 unfold lin3e218_limit.credit in B,G. lia.
Qed.
Lemma incoming_mod ka d y :
 (3<=ka)%nat -> low_res ka -> upperOK ka d ->
 (Z.of_nat (upperMass ka d y) mod 4=(Z.of_nat y+2) mod 4)%Z.
Proof.
 intros K R H. pose proof (R _ (proj1 H)) as M.
 assert (A:(0<=d)%Z) by exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (lvk2_K ka K))))) (proj1 (proj2 H))).
 pose proof (OGPE_R _ (regP2 ka K)) as O. fold (upperP ka) in O.
 assert (D:(Z.of_nat (upperP ka) mod 4=0)%Z) by
  (change (Z.of_nat (PL ka 1) mod 4=0)%Z;destruct (PL_mod4 ka 0);lia).
 unfold upperMass. cbv zeta. rewrite Z2Nat.id by lia. lia.
Qed.
