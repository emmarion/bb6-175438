From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e395_band lin3e504_hist lin3e557_fields lin3e584_plan lin3e671_law lin3e695_bridge lin3e697_seven lin3e698_blank lin3e702_case lin3e705_end lin3e706_shape lin3e716_fields lin3e716_seed lin3e719_back lin3e719_fixed lin3e719_law lin3e719_room lin3e720_land lin3e720_law lin3e720_second lin3e727_after lin3e728_ends lin3e728_guard lin3e729_inner lin3e730_fixed lin3e730_pass lin3e758_meter lin3e759_out lin3e760_front lin3e760_root lin3e760_second lin3e91_chain lin3e93_sweep lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e221_loop lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law lin3e91_chain lin3e557_fields lin3e716_fields lin3e720_land lin3e720_second lin3e695_bridge lin3e697_seven lin3e698_blank lin3e702_case lin3e705_end lin3e706_shape lin3e716_seed lin3e719_fixed lin3e719_back lin3e719_room lin3e719_law lin3e720_law lin3e730_pass lin3e727_after lin3e728_guard lin3e728_ends lin3e729_inner lin3e730_fixed.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e584_plan lin3e758_meter lin3e759_out.
Import ListNotations.
From L3 Require Import lin3e395_band lin3e760_second lin3e760_root lin3e760_front lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e678_scale.dropScale lin3e227_upper.tollL lin3e525_bridge.freeAt lin3e546_gate.rootLimit lin3e653_start.horizonX lin3e668_law.finalCall lin3e716_iter.rearAfter afterRootSize slots lin3e507_seq.fee lin3e288_reserve.save lin3e549_second.normalGap lin3e505_pay.exitPay lin3e525_tick.sixGap secondTail lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e724_law.twoSize rowBase lin3e729_outer.baseRear.
Theorem carry_base_cycle cap n q c Y :
 let k:=level n in (initial_width (S n) (Fb1R (S n))<=cap)%Z -> 7<=k -> lowerBand k q -> wideRoom k q ->
 Nat.even (S n)=true -> leftCount (S n)=1 -> 12<=rootDate k -> rootDate k mod 4=3 -> withBase n (rootDate k) Y c ->
 exists dst,c -[tm]->+ dst /\ metRead cap (S n) (upperP k) (afterRootSize n q) (bothRear k (rootDate k) Y) dst.
Proof.
 intros k Bound0 K H J E L Bound Digit A.
 set (C:=rootDate k). set (d:=lowD k 3). set (r:=lin3e504_hist.due k 0). set (m:=markerAt 2 C).
 destruct (base_fields n C c Y K (root_date k K) A) as (G & a & b & T & Fields & I & Start).
 set (B:=originalRear k G a b T).
 assert (Seed:rootSeed k C C m B).
 { exists G,a,b,T. split;[exact (proj1 Fields)|]. left.
   exact (conj (proj1 (first_wide k q K H J)) (conj eq_refl (conj eq_refl eq_refl))). }
 destruct (fixed_rise n q c C m B T _ K H Seed Start (root_kept d r C m G a b T I))
    as (z & Path & Arrive).
 destruct (carry_sweep_with cap n q _ z Bound0 K H E L Arrive) as (v & Sweep & F).
 destruct (carry_return_rear cap n q v B K H J F) as (dst & Run & D).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Path Sweep) Run)|].
 destruct Fields as (_ & Vis & T0). unfold B in D. fold k C in Vis. fold C in Bound,Digit.
 rewrite (third_phase k C Bound Digit),(request_fields k _ ltac:(lia)) in Vis.
 injection Vis as _ U V W. subst G a b T. exact D.
Qed.
Theorem carry_through_second cap n R c q :
 let k:=level n in let C:=rootDate k in let B:=rowBase k R in
 (initial_width (S n) (Fb1R (S n))<=cap)%Z -> 7<=k -> beforeTwo n R c -> firstEdge k -> lowerBand k q -> wideRoom k q ->
 Nat.even (S n)=true -> leftCount (S n)=1 -> 12<=C -> C mod 4=3 -> endsFit k C ->
 exists dst,c -[tm]->+ dst /\ startTwo k B /\
 tracked cap (S n) 10 false (Pnx (upperP k)) (afterTwo n q C) B dst.
Proof.
 intros k C B Bound0 K Entry [_ Test] H J V L D E Fit.
 pose proof (root_date k K) as F.
 destruct (second_base n C R c K F Entry Test) as (v & Run & First).
 assert (Base:startTwo k B).
 { destruct First as (T & w & _ & U & _). exact U. }
 destruct (carry_base_cycle cap n q v B Bound0 K H J V L D E First) as (y & Turn & Slots).
 destruct (carry_advance_slots cap n q C y B K F D E H J Slots) as (z & A & Frozen).
 destruct (carry_second_arrival cap n q C B z K F D E H J Frozen) as (a & Y & Next).
 destruct (carry_expose_turns cap n q C B a K eq_refl H J Next) as (b & X & Old).
 destruct (carry_sweep_second cap n q C B b K eq_refl H J (two_ends k C K F Fit) Old)
    as (dst & P & End).
 exists dst. split;[|exact (conj Base End)].
 exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run Turn)
    (evstep_trans _ _ _ _ A (evstep_trans _ _ _ _ Y (evstep_trans _ _ _ _ X P)))).
Qed.
Theorem seed_seven :
 (initial_width 4 (Fb1R 4)<=p4 (altitude 8 2-7))%Z -> secondBudget.
Proof.
 intros Bound r w R mid Run Price Old Ch X.
 pose proof (proj1 root_seven) as D.
 assert (Z:12<=rootDate 7 /\ rootDate 7 mod 4=3 /\ endsFit 7 (rootDate 7)).
 { rewrite D. split;[lia|]. split;[vm_compute;reflexivity|exact fit_seven]. }
 destruct (carry_through_second _ 3 _ mid 3484 Bound (le_n 7) X (proj1 prices_seven)
   lin3e702_case.lower_seven wide_seven eq_refl seven_left (proj1 Z)
   (proj1 (proj2 Z)) (proj2 (proj2 Z))) as (v & Y & Base & End).
 change (level 3) with 7 in End. rewrite D in End.
 exists v. exact (conj Y End).
Qed.
