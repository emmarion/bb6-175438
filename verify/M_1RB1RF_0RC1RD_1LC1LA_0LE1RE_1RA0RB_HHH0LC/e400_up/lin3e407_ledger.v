From BusyCoq Require TM.
From L3 Require lin3e194_cut.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e203_ret lin3e209_supply lin3e216_room lin3e213_train lin3e115_entry lin3e361_zero lin3e359_end lin3e362_gate lin3e222_child lin3e222_guard lin3e365_bound lin3e363_gap lin3e363_sign lin3e362_room lin3e366_join lin3e220_front lin3e370_mass lin3e370_limit lin3e407_train lin3e407_stack lin3e105_skel lin3e366_drop lin3e366_train lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma bill_mod z p I : (billD z (valueD p I) mod 4=0)%Z.
Proof. unfold billD,valueD. rewrite p4S'. lia. Qed.
Definition fundedD_tag m Fb R d lim src a :=
 let ka:=S m+2 in let z:=depthD ka in
 exists y f, (p4 (S z)<=Z.of_nat y<=120*p4 z /\ tagged lim (d-power (next_size (P0K ka))-power z) f)%Z /\
 src -[tm]->+ postD m Fb R a y f.
Theorem both_bounds_tag m Fb R d lim src a :
 let ka:=S m+2 in
 5<=i0K ka -> can_enter ka a -> permit3 ka (i8K ka a) -> exceeds ka a ->
 (power (next_size (P0K ka))+2*power (depthD ka)<=d)%Z ->
 returned12_tag m Fb R d lim src a -> fundedD_tag m Fb R d lim src a.
Proof.
 intros ka J C A D Budget (v & h & c & b & g & ((_ & Hi) & ((Far & MaxGap) & Tag)) & X & s & n & T & Run & Hit & M & W & Q & Path).
 assert (K:3<=ka) by (unfold ka;lia).
 fold ka in Hi,Far,MaxGap,X,T.
 pose proof X as (Birth & _ & _ & Credit & Space & _).
 pose proof (falls_short ka a c g K J C D Birth Credit Space) as (Pos & _).
 pose proof (four_pos (PK ka)).
 pose proof (lin3e365_bound.gap_ceiling _ _ _ _ _ _ K J X) as Cap.
 pose proof (compare_p4 (S (S (next_size (P0K ka)))) (above ka)
   ltac:(unfold above,childWidth,PK,next_size,end_size,tsize;lia)) as Scale.
 rewrite fourS in Scale. pose proof (four_pos (S (next_size (P0K ka)))).
 pose proof (ascent_mass ka (i8K ka a) (rear10 ka a g) s n (N.of_nat (afterChild ka (remainE (PK ka) g b)))
   K A ltac:(clear - Pos H;lia) T ltac:(clear - Scale Hi Cap H0;lia)) as Bound.
 destruct Hit as (_ & _ & Small & _).
 rewrite (shapeD m R h) in Path,Run.
 destruct (train_return (above ka) (spanD ka) _ W _ h (scalesD ka) M Q
   ltac:(clear - Budget Far;unfold depthD in Budget;lia)) as (((L & U) & E) & Step).
 match type of Path with _ -[_]->* cfgS _ _ ?l ?j _ =>
 destruct (Step l j R) as (y & (Y & Exact) & Move);
 pose proof (return_limit _ _ _ _ _ j (scalesD ka) M Q Small
   ltac:(eapply Z.le_trans;[|exact Bound];apply Nat2Z.inj_le;apply Nat.le_sub_l)) as Max end.
 rewrite (Nat2N.id (lin3e194_cut.remGap _ _)) in Exact.
 rewrite Nat2N.id in Move,Path. rewrite Nat2N.id in Move.
 match type of E with Z.of_nat ?f = _ => exists y,f end. split.
 - split;[split;[exact Y|clear - Max Exact;unfold depthD;unfold ka in *;rewrite Exact;exact Max]|]. unfold depthD. fold ka.
   match type of E with context [billD ?z0 (valueD ?p0 ?I0)] => pose proof (bill_mod z0 p0 I0) as Zero end.
   unfold tagged. clear - E Far U MaxGap L Tag Zero. unfold ka in *. lia.
 - eapply progress_evstep_trans;[exact Run|]. eapply evstep_trans;[exact Path|exact Move].
Qed.
