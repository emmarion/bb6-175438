(* A returning register reads a trail with a wide or lean last gap, and nothing or one older word behind. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require root_last_turn level_death list_read pair_first pair_three token_formula token_window trail_turn turn_half register_state route_form
 row_after_cut size_level slot_two_words trail_broad trail_end trail_words.
From L3 Require Import pair_turn row_visit strip_visit token_balance.
Import pair_first pair_three token_formula token_window slot_two_words row_visit trail_broad trail_words size_level register_state pair_place
 route_form row_after_cut.
Local Open Scope nat_scope.
(* Every pass over a trail reads it here: an opening, a refused contact and a landing differ only in the list of objects behind the first gap,
   and that list is read by the same law as the slot of a row (slot_two_words.read_list). *)
(* From five sizes on the width of the register gives the next size. *)
Lemma wide_size k P0 y : 3<=k -> 5*PK k+8<=y -> Pnx (PK k)<=regSize P0 y.
Proof.
 intros K Y. apply (size_eighth P0 (PK k) _ y ltac:(pose proof (proj1 (size_costs.regP k K));lia) (le_n _)). pose proof (Nat.div_mod_eq (PK k) 8). unfold Pnx. lia.
Qed.
(* The pass over the trail behind n turns at the slot v (slot_two_words.slotAfter). Its head stands n pairs behind the slot and dies in full, so the list that the
   turns have left stays whole. The register comes back as from the pair p of the turn: neither the phase of the slot nor n changes its width. *)
Theorem trail_exit {c o m} (RT:Route c o m) p s v n g l R src : let k:=S m+2 in let P:=PK k in let h:=n+(visit_step.visit_slot.phaseR v+p) in
 let t:=length (slotTail P v)+s in let a:=firstIndex o h in let j:=a-2 in
 n<=1 -> 2*h+10<=cntA m o -> 4*t+4<=j -> (tokJ k (j+2) (t+2)<=14)%Z -> (capK k<=tokJ k j (t+1))%Z -> slotAfter P v n g l ->
 trail_turn.TrS k a t g (tapeOf l R) (list_read.leftFrom k a (level_death.Lres m)) src -> reaches c m (leavesAt c m (exitW RT (trail_end.turnsLeftO o m p) s)) R src.
Proof.
 intros k P h t a j N1 N J4 Full Cap ((G & Next & W1) & Size) Start. assert (K:3<=k) by (unfold k;lia). assert (Ex:pair_turn.expOK j (2+t)) by (unfold pair_turn.expOK;lia).
 destruct (tail_cells P v) as (Law & _). set (i:=n+visit_step.visit_slot.phaseR v) in *. set (u:=trail_end.turnsLeftO o m h).
 assert (U4:4<=u) by exact (root_last_turn.space_turnsO o m h N). assert (Ph:visit_step.visit_slot.phaseR v<=3) by (destruct v as [[? [?|]] [?|]];cbn;lia).
 assert (I4:i<=4 /\ s<=t) by (unfold i,t;lia). destruct I4 as (I4 & St).
 assert (Cells:cellsOf l+t=i*(P+3)+s) by (unfold i,t;rewrite Size,Nat.mul_add_distr_r;lia).
 rewrite (trail_end.turns_gap o m p h i ltac:(unfold h,i;lia) ltac:(lia)). fold u. clearbody i.
 destruct (trail_pass o m _ h t g R l src ltac:(lia) Ex Full Cap G Next Start) as (w & dst & Run & At & E & W0 & Good). refine (landed Run At _). fold k P u in E,Good. clear Run At Start.
 assert (Ub:u<=P0K k /\ t<=P0K k).
 { pose proof (turn_half.count_smallO o m) as Cs. fold k in Cs. destruct (trail_end.turns_specO o m h ltac:(lia)) as (_ & Tu). fold u in Tu.
   unfold pair_turn.expOK,j,a,firstIndex in Ex. destruct o;cbn [origin] in Ex;lia. }
 pose proof (rt_band RT) as Band. pose proof (seed_small o m) as Tag. fold k P in Band.
 assert (PKe:P=2*P0K k+2) by reflexivity. pose proof (proj1 (large_scale k K)) as Big.
 pose proof (exit_width RT u i s) as Wx. fold k P in Wx. set (w0:=rt_w RT) in *. set (tag:=trail_end.tailSeedO o m) in *.
 assert (Li:u*(P+3)<=P0K k*(P+3) /\ i*(P+3)<=4*(P+3) /\ 4*(P+3)<=u*(P+3)) by (repeat split;apply Nat.mul_le_mono_r;lia).
 destruct (proj2 (Good (w0-2) (wide_size k P (w0-2+(cellsOf w+0)) K ltac:(fold P;lia))) (facing (rt_f RT),2)
   ltac:(split;[left;symmetry;exact (proj2 (last_gap k K))|destruct (rt_f RT);discriminate])) as (F2 & En). replace (w0-2+2) with w0 in F2 by lia.
 apply (route_read RT). fold k. intros d0 D0.
 destruct (read_list P ltac:(lia) (strip_visit.head c) (w++l) R (head_bit c) w0 _ _ d0 ltac:(lia) F2 D0) as (ob & len & s1 & S1 & Eq & fr & b & y1 & Ey & Y & M).
 exists ob,len,s1. split;[exact S1|]. split;[exact Eq|]. rewrite cellsOf_app,wordsOf_app in Y. rewrite Ey in En.
 exists fr,y1,b. split;[lia|]. split;[exact En|].
 (* from here on the width alone gives the size *)
 assert (Sz:Pnx P<=roomOf y1) by exact (wide_size k 0 y1 K ltac:(fold P;lia)).
 assert (E1:regSize (upperP k) y1=regSize P y1) by (unfold regSize;change (upperP k) with (Pnx P);unfold Pnx in *;lia).
 unfold stands. fold k. rewrite E1. exact M.
Qed.
