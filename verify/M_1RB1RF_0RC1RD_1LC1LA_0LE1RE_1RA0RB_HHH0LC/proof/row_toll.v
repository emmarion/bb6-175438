(* A row whose price pays the toll, and the size at which a smaller price lands. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require landing_residue price_register register_jump row_gaps row_order row_turns size_costs size_level strip_search word_top.
From L3 Require Import row_table.
Import size_costs row_turns register_jump price_register row_gaps size_level landing_residue row_table row_order.
Local Open Scope nat_scope.
Local Opaque UKg AP LpN mZ.
(* The size at which a register x of size P lands: the largest K with startBand K <= tollL P - x. *)
Definition fall P x := boundary_at (fun K=>(startBand (S K)<=?UKg P-x)%Z) P.
(* A price x past size P that misses the toll by D leaves D - 2 LpN n - 4 - x mod 4 at a size n. By its last digits this is far below 0 where
   it is negative; so D does not fall between two sizes, and the climber lands at the largest size K with startBand K <= D. *)
Theorem aligned_drop P h j x : let K:=fall P x in size_costs.RegSz P -> (x mod 2=1)%Z -> (h<=j<P)%nat -> strip_search.lowDigits P h (strip_search.lowStart P x) ->
 (startBand j<=UKg P-x)%Z -> (AP P<x)%Z -> j<=K /\ dropAt P x K.
Proof.
 intros K R O HP C S0 B. set (D:=(UKg P-x)%Z) in *.
 pose proof (strip_search.low_h _ _ _ C) as H2. pose proof (Z.mod_pos_bound x 4 ltac:(lia)) as X4. pose proof (AP_UKg P) as U.
 destruct (boundary_spec (fun K=>(startBand (S K)<=?D)%Z) P) as (KP & End & Paid). change (boundary_at _ P) with K in KP,End,Paid.
 assert (Bd:forall i,i<=K -> 0<i -> (startBand i<=D)%Z).
 { intros [|i] J Pos;[lia|]. apply Z.leb_le,(Paid i). lia. }
 assert (Lt:K<P).
 { destruct (Nat.eq_dec K P) as [E|N];[|lia]. pose proof (Bd P ltac:(lia) ltac:(lia)) as Top. unfold startBand in Top. unfold D in Top. clear - Top U B. lia. }
 assert (Up:(D<startBand (S K))%Z) by (destruct End as [E|E];[lia|apply Z.leb_gt;exact E]).
 assert (J:j<=K).
 { destruct (le_lt_dec j K) as [J|J];[exact J|]. pose proof (word_top.LpN_mono (S K) j J). unfold startBand in *. lia. }
 pose proof (Bd K (le_n _) ltac:(lia)) as V.
 pose proof (separate_exact K) as Se. pose proof (kapG_le 3 K) as Kp.
 assert (En:(D<=endBand K)%Z).
 { pose proof (strip_search.fall_rest P (S K) h x R C ltac:(lia) ltac:(clear - J Lt HP;lia)) as N. unfold startBand in Up,Se. cbv zeta in N. fold D in N. clear - O N Up Se Kp X4 J Lt. lia. }
 pose proof (proj2 (band_range K D) (conj V En)) as Rg.
 split;[exact J|]. split;[lia|]. change (UKg P-x)%Z with D. replace (UKg K-D)%Z with (x-UKg P+UKg K)%Z in * by (unfold D;ring).
 apply (drop_lands P K x ltac:(lia) ltac:(lia) O);clear - Rg;lia.
Qed.
Local Transparent UKg AP LpN mZ.
Local Opaque AP valueAt.
Lemma neighbor_pays d r u j :
 viable d r -> j<u -> (AP (dP d)<valueAt d r u j)%Z -> (tollL (dP d)<=valueAt d r u (S j))%Z.
Proof.
 intros V J A. rewrite adjacent by assumption. pose proof (mark_grows d r (pred u) j V ltac:(lia)) as E.
 replace (S (pred u)) with u in E by lia. destruct (toll_ratio d (proj1 V)). lia.
Qed.
(* If an earlier price exceeded AP, its successor would already
   pay the toll. This works for every marker on every viable row. *)
Lemma before_toll d r u h :
 viable d r -> h<=u -> (valueAt d r u h<tollL (dP d))%Z ->
 forall i,i<h -> (valueAt d r u i<=AP (dP d))%Z.
Proof.
 intros V H X i I.
 apply Z.nlt_ge. intro Past.
 pose proof (neighbor_pays d r u i V ltac:(lia) Past) as N.
 pose proof (mark_order d r u (S i) u h V ltac:(lia) (le_n _) ltac:(lia)).
 lia.
Qed.
