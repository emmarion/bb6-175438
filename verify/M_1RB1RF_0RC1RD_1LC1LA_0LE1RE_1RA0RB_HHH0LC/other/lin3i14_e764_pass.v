From L3 Require lin3e221_loop lin3e38_lvl lin3e39_inst lin3e41_tow lin3e570_row lin3e573_order lin3e584_row lin3e587_edge lin3e634_seed lin3e635_stream lin3e636_ports lin3e637_depth lin3e641_seed lin3e642_clock lin3e642_pay lin3e644_coeff lin3e644_row lin3e644_transfer lin3e648_rules lin3e648_wide lin3e653_find lin3e653_site lin3e655_pass lin3e764_clock lin3i14_e647_price lin3i14_e764_keep.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e584_row lin3e570_row lin3e635_stream lin3e634_seed lin3e636_ports lin3e637_depth lin3e38_lvl lin3e642_pay lin3e642_clock lin3e644_row lin3e644_transfer lin3e644_coeff lin3i14_e647_price lin3e648_wide lin3e648_rules lin3e587_edge lin3e573_order lin3e641_seed lin3e39_inst lin3e653_find lin3e655_pass.
Import ListNotations.
From L3 Require Import lin3e764_clock lin3i14_e764_keep lin3e653_site.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile update next_input rowFund lin3e630_seed.fourFund limitAt deepState finalPrice.
Section Shift.
Variable start:nat.
Theorem pin_passZ n k b z r B h m A D Q s :
 let d:=profile k z in let y:=next_input d r h in let u:=limitAt d r m in
 let j:=(u-h-4)/4 in
 k=level n -> 1<=z -> k=z+S b+6 -> (h=3 \/ h=5) ->
 S D=3+z -> timedZ start (S D) Q ->
 rowFacts k z r (S b) B -> trackedZ start n s D Q d r m A ->
 parent_age h (horizon b 10)<=m<parent_age h (horizon b 11) ->
 exists C,horizon b 10<=j<horizon b 11 /\ rowFacts k (S z) y b C /\
 trackedZ start n (update s (S D) d r m u) (S D) (shiftedDate Q h) (profile k (S z)) y j (shifted A d r h).
Proof.
 intros d y u j K0 Z0 K H I0 Time F [V Ret] [L U].
 pose proof (profile_rules k z _ _ _ h ltac:(lia) ltac:(lia) F ltac:(lia)) as Rules.
 destruct (profiles k z ltac:(lia) ltac:(lia)) as (W & R & _).
 pose proof (provision_bounds k z _ _ ltac:(lia) (proj1 F) W) as [Low High].
 fold d in W,R,Rules,Low,High.
 set (p:=parent_age h (horizon b 10)) in *.
 assert (S0:h+8<=p /\ p<=S (bound_age (S b))).
 { unfold p,parent_age. rewrite left_clock. pose proof (left_enough b).
   unfold visits_left in *. cbn [bound_age]. lia. }
 pose proof (proj1 (proj2 Rules)) as P.
 assert (T:lin3e587_edge.inRange d r (p-1)).
 { split;[exact Low|]. exact (Z.le_trans _ _ _ (row_order d r (p-1) (bound_age (S b)) W P ltac:(lia)) High). }
 destruct (next_cap n D Q d r (profile k (S z)) h m A (horizon b 10)
   R (profile_next _ _) ltac:(lia) ltac:(destruct H as [->| ->];reflexivity) Rules T V L)
   as (v & J & M & Cl & G).
 assert (Eq:v=j) by exact (calculated_child _ _ _ _ _ Cl). subst v.
 pose proof (limit_spec d r m) as Pay. fold u in Pay.
 destruct Cl as (w & C & Bnd).
 assert (Eq:w=u) by exact (eq_sym (limit_eq _ _ _ _ C)). subst w.
 assert (Depth:S D=S (S (S z))) by lia.
 assert (P0:dP d=PL (level n) (S (S D))) by (rewrite Depth,<-K0;reflexivity).
 assert (L0:dlam d=lamT (S D)) by (rewrite Depth;reflexivity).
 pose proof (narrowZ start n s D Q d r m A h u ltac:(lia) P0 L0 Time (conj V Ret) Rules Pay
   ltac:(unfold parent_age in Bnd;lia) Low) as Small.
 exists (baseGain (lamT (S (rowIndex z))) h*B)%Z.
 split;[unfold parent_age in M,U;lia|]. split.
 2:{ split;[exact G|]. intros Rt t c (a & (Pr & E & _) & C0) _.
     refine (pin_residualZ start n _ d r A u (parent_age h j) Rt a c (proj1 (proj1 (proj1 Small))) (proj2 Small)
       Bnd _ Pr ltac:(rewrite E;reflexivity) C0).
     intros i Y. exact (proj1 (proj2 (proj2 Rules)) i (proj2 (proj2 Pay) i (proj2 Y))). }
 destruct Rules as (_ & _ & Fund & Four & _).
 assert (All:forall i,i<p -> rowFund d r i).
 { intros i I. exact (Fund _ (Z.le_trans _ _ _ (row_order d r i (bound_age (S b)) W P ltac:(lia)) High)). }
 apply (facts_transfer k z r b B h ltac:(lia) F H).
 - replace h with (h+4*0) at 1 by lia. apply Four. intros. apply All. lia.
 - replace (h+4) with (h+4*1) by lia. apply Four. intros. apply All. lia.
Qed.
Theorem selected_deepZ n k b z r B m A D Q s :
 k=level n -> S (S start)<=z -> k=z+b+6 -> S D=3+z -> timedZ start (S D) Q ->
 rowFacts k z r b B -> trackedZ start n s D Q (profile k z) r m A ->
 horizon b 10<=m<horizon b 11 ->
 returnsZ start n (locateZ start k z b r m s) (profile k (z+b)) (finalPrice (profile k) z r b)
    10 (deepState (profile k) z r b A).
Proof.
 induction b as [|b IH] in z,r,B,m,A,D,Q,s |- *;intros E Z0 K I0 T F V L.
 - cbn [horizon] in L. assert (m=10) by lia. subst m.
   rewrite Nat.add_0_r. exact (proj2 V).
 - destruct (pin_passZ n k b z r B 5 m A D Q s E ltac:(lia) K (or_intror eq_refl) I0 T F V L)
     as (C & J & G & W).
   assert (S0:strideZ start z=5) by (unfold strideZ;destruct (Nat.eqb_spec z (S start));lia).
   rewrite I0 in T. pose proof (time_step start z Q ltac:(lia) T) as Y. replace (3+S z) with (S (S D)) in Y by lia. rewrite S0 in Y.
   cbn [locateZ]. rewrite S0,<-I0. replace (z+S b) with (S z+b) by lia.
   exact (IH (S z) _ C _ _ (S D) (shiftedDate Q 5) _ E ltac:(lia) ltac:(lia) ltac:(lia) Y G W J).
Qed.
End Shift.
