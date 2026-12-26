From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e203_ret lin3e20_zone lin3e213_pair lin3e222_child lin3e222_values lin3e359_end lin3e35_kap lin3e360_open lin3e361_end lin3e361_train lin3e361_zero lin3e365_bound lin3e365_merge lin3e365_odd lin3e480_early lin3e485_clock lin3e485_same lin3e486_cross lin3e487_bound lin3e489_up lin3e490_anchor lin3e490_max lin3e490_ten lin3e9_inv lin3e134_tok.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e194_cut lin3e209_supply lin3e213_train lin3e216_room lin3e222_guard lin3e366_drop lin3e366_join lin3e370_limit lin3e480_prices lin3e490_post lin3e491_mass lin3e407_stack lin3e407_train lin3e407_ledger lin3e366_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition tag_odd m Fb R d lim src :=
 let ka:=S m+2 in let p:=P0K ka in let q:=next_size p in
 let l:=from_index m Fb 12 in let g:=gap_at_six ka in let w:=reserve10 ka in
 exists v h c b, (p4 (S q)<=Z.of_nat v<=3*p4 (S q) /\ tagged lim (d-power q) h)%Z /\
 saved ka v c b /\
 let t:=remainE (PK ka) g b in let r:=suffix12 m R h in
 (p4 (sizeM ka)<=Z.of_nat (afterChild ka t)<=Z.of_nat v)%Z /\
 exists s n, childNumbers ka 10 3 w s n /\
 let dst:=ascent ka l (kept_at ka 10) s n t r in
 src -[tm]->+ dst /\
 oddStop (above ka) s n (N.of_nat (afterChild ka t)) (ls l (btoks (kept_at ka 10))) r dst.
Theorem preserve_odd m Fb R d lim src : 6<=S m+2 ->
 regular_stack_tag m Fb R d lim src -> tag_odd m Fb R d lim src.
Proof.
 intros K Start. set (ka:=S m+2) in *. assert (H:3<=ka) by lia.
 pose proof (proj1 (fits_open ka K)) as J.
 destruct (stack_budget_tag m Fb R d lim src J Start) as (v & h & ((Lo & Hi) & Far) & Run).
 destruct (save_both m Fb R v h K Lo) as (c & b & X & Next).
 destruct (saved_merge m Fb R v h c b K X) as (W & rho & n & Paid & Step).
 fold ka in Lo,Hi,Far,X,W,Paid,Step.
 pose proof X as (_ & _ & _ & F & _ & _ & L).
 set (t:=remainE (PK ka) (gap_at_six ka) b) in *.
 assert (Y0:sizeE (PK ka)=sizeM ka) by (unfold sizeE,tailSize,sizeM,PEof;lia). rewrite Y0 in L.
 destruct (climb_fixed ka (from_index m Fb 12) (kept_at ka 10) t (suffix12 m R h) rho n K W Paid F L)
  as (G & s & z & Num & Up).
 pose proof (test_bound _ K F) as Limit.
 pose proof (proj2 (falls_all _ K F)) as Y.
 pose proof (saved_ceiling ka v c b H J X) as Room. fold t in Room.
 pose proof (available ka v H Hi) as U.
 exists v,h,c,b. split;[exact (conj (conj Lo Hi) Far)|]. split;[exact X|].
 split;[exact (conj G Room)|]. exists s,z. split;[exact Num|]. split.
 - eapply progress_trans;[exact Run|]. eapply progress_trans;[exact Next|].
   eapply progress_trans;[exact Step|exact Up].
 - apply (next_stop _ _ _ _ _ _ _ _ _ _ H Num (conj Y Limit)).
   rewrite nat_N_Z. exact (Z.le_trans _ _ _ Room U).
Qed.
Definition tag_saved m Fb R d lim src :=
 let ka:=S m+2 in let z:=depthD ka in
 exists y f, (p4 (S z)<=Z.of_nat y<=120*p4 z /\ tagged lim (d-power (next_size (P0K ka))-power z) f)%Z /\
 src -[tm]->+ post_saved m Fb R y f.
Theorem preserve_saved m Fb R d lim src :
 let ka:=S m+2 in
 6<=ka ->
 (power (next_size (P0K ka))+2*power (depthD ka)<=d)%Z ->
 tag_odd m Fb R d lim src -> tag_saved m Fb R d lim src.
Proof.
 intros ka K6 Budget (v & h & c & b & ((_ & Hi) & (Far & BoundH) & Tag) & X & (_ & Cap) & s & n & T & Run & Hit & M & W & Q & Path).
 assert (K:3<=ka) by (unfold ka;lia).
 fold ka in Hi,Far,BoundH,X,T.
 pose proof X as (_ & _ & _ & Space & _).
 pose proof (falls_all ka K6 Space) as (Pos & _).
 pose proof (four_pos (PK ka)).
 pose proof (proj2 (early_price ka 10 3 K6 ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia))) as A.
 fold ka in Cap.
 pose proof (compare_p4 (S (S (next_size (P0K ka)))) (above ka)
   ltac:(unfold above,childWidth,PK,next_size,end_size,tsize;lia)) as Scale.
 rewrite fourS in Scale. pose proof (four_pos (S (next_size (P0K ka)))).
 pose proof (ascent_band ka 10 (reserve10 ka) s n (N.of_nat (afterChild ka (remainE (PK ka) (gap_at_six ka) b)))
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
 - split;[split;[exact Y|clear - Max Exact;unfold depthD;unfold ka in *;rewrite Exact;exact Max]|]. unfold depthD. fold ka. match type of E with _=(_-lin3e366_drop.billD ?z0 (valueD ?p0 ?I0))%Z =>
   pose proof (bill_mod z0 p0 I0) as Zero end.
   unfold tagged. clear - E Far U BoundH L Tag Zero. unfold ka in *. lia.
 - eapply progress_evstep_trans;[exact Run|]. eapply evstep_trans;[exact Path|exact Move].
Qed.
