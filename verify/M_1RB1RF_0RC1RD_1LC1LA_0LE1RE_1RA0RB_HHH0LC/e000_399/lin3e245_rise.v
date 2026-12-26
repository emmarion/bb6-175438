From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e227_relay lin3e236_turns lin3e237_affine.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e237_meet lin3e237_next lin3e229_test lin3e223_cycle lin3e228_loop lin3e243_affine lin3e229_window lin3e244_cap lin3e244_loop lin3e245_test lin3e245_fund lin3e245_meet.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition rise4 ka N k i t m l Rt d z a w dst :=
 exists rs y,
 let st:=triple ka i t rs y in
 length rs=m /\ rs<>[] /\ ready4 ka i t rs y /\
 synced ka (last rs 0%Z) (Z.of_nat (y-2)) /\
 passesU ka w (balanceAt ka (thrice nextEight i) (thrice twoExtra t)) st /\
 FourthAt ka N k i t l Rt rs y d z a dst.
Theorem fourth_rise n N k i t m l Rt r h u z a c j w w' :
 let ka:=level n in let d:=shift3 ka u r in
 lifts ka w -> 2*thrice fourMore k<=N -> window ka i t (S (S (S j))) ->
 2<=j -> S (S m)<=17*j -> length (rsOf z)+u<=h ->
 passes3 ka w' d z -> funded3 ka a z ->
 Stack3 n N k i t m l Rt r h u z c ->
 exists dst, c -[tm]->+ dst /\ rise4 ka N k i t m l Rt d z a w dst.
Proof.
 intros ka d W J V A L R Pass Fund
   (F & P & rs & b & Len & Ne & B & Sync & Bal & U).
 destruct (meet_third n N k i t l _ rs (N.to_nat b) c j w (reenter3 _ _ B)
    Ne W J V A ltac:(rewrite Len;exact L) U) as (_ & H & Test & mid & Q & Meet).
 destruct (fourth_meet ka N k i t l Rt rs (N.to_nat b) d z a w' mid
   ltac:(unfold ka,level;lia) P (series_cap ka r h u _ F R) Pass Fund Bal Meet)
   as (dst & Run & Z0).
 exists dst. split;[exact (progress_trans _ _ _ _ Q Run)|].
 exists rs,(N.to_nat b). exact (conj Len (conj Ne (conj H (conj Sync (conj Test Z0))))).
Qed.
