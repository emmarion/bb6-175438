From L3 Require lin3e20_zone lin3e227_upper lin3e318_three lin3e38_lvl lin3e41_tow lin3e525_tick lin3e565_seed lin3e565_tail lin3e566_core lin3e566_stream lin3e570_row lin3e570_slots lin3e572_depth lin3e572_real lin3e584_plan lin3e584_row lin3e641_early lin3e642_pay lin3e648_initial lin3e653_find lin3e653_start lin3e658_general lin3e672_lean lin3e729_ready lin3e729_row lin3e766_base lin3e768_prior lin3e768_room lin3e771_clock lin3e771_four lin3e771_paid lin3e771_retry lin3e771_scale lin3e772_clock.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e20_zone lin3e41_tow lin3e584_row lin3e584_plan lin3e570_row lin3e570_slots lin3e525_tick lin3e38_lvl lin3e642_pay lin3e565_seed lin3e565_tail lin3e572_real lin3e641_early lin3e572_depth lin3e648_initial lin3e566_core lin3e653_find lin3e653_start lin3e658_general lin3e729_row lin3e729_ready lin3e566_stream.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount lin3e634_seed.next_input lin3e695_turn.firstTest lin3e637_depth.finalPrice lin3e637_depth.deepState.
Local Open Scope nat_scope.
Local Opaque lin3e766_roll.retryTest lin3e766_view.retryRow lin3e766_view.retryParent.
From L3 Require Import lin3e766_base lin3e566_stream lin3e566_core lin3e570_slots.
Local Open Scope nat_scope.
Local Opaque rowPrice rowGap feeAt.
From L3 Require Import lin3e318_three lin3e768_prior lin3e768_room lin3e584_row lin3e584_plan lin3e570_row lin3e771_retry lin3e771_paid lin3e771_scale lin3e771_clock lin3e658_general lin3e648_initial lin3e729_ready lin3e766_base lin3e38_lvl lin3e672_lean lin3e771_four lin3e772_clock.
Local Open Scope nat_scope.
Theorem fourth_range k T :
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in
 let x:=horizonX k in let y:=horizonY k in let h:=thirdLength y in let t:=thirdDate h in
 let g:=feeAt d r t in let gf:=savedAt d r t (rowGap d r h) in
 7<=k -> y<thirdLength x -> y=t+3 -> rapid d ->
 (dM d<rowPrice d r y)%Z -> (0<=rowPrice d r y)%Z ->
 walks (Pnx (dP d)) (further (dP d) (rowPrice d r y) g gf)
   [] (fourthRuns k T) [] (extraRuns k T).
Proof.
 intros d r x y h t g gf K J E Rap Ex Band.
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y.
 fold x y in X,Y.
 pose proof (fourth_relation k x y K X Y) as Next. fold d in Next.
 pose proof (last_input k x y K X Y J E Band) as In. fold d r h t g gf in In.
 pose proof (final_group k x y K X Y J E Band h (le_n _)) as Ready.
 pose proof (proj2 (third_room k (k-7) x y ltac:(lia) X Y)) as W.
 change (visits_left (S (k-7))<=h) in W. pose proof (left_enough (S (k-7))).
 assert (Low:(4^Z.of_nat (dP d)<=8*rowPrice d r y)%Z).
 { exact (first_floor (PL k 3) _ (regPL k 3 ltac:(lia)) Ex). }
 assert (Et:t=localDate (S h)) by apply date_three.
 assert (Eq:y=localDate (S h)+3) by lia.
 assert (Sent:sentAt d r (localDate (S h)) (rowGap d r h)=rowIn (profile k 0) (amount k 0) h).
 { rewrite <-Et. unfold sentAt. rewrite <-E. exact In. }
 assert (Pay:(tollL (dP (profile k 0))<=rowPrice (profile k 0) (amount k 0) h)%Z).
 { refine (paid_next d r h _ _ Rap Ready _ Next (fourth_cap k K) ltac:(lia) Sent).
   rewrite <-Eq. exact Low. }
 rewrite In, <-(proj1 Next).
 pose proof (limit_spec (profile k 0) (amount k 0) h) as Stop.
 pose proof (extend_stop _ _ _ _ (proj1 (proj2 (broad_profile k 0 K ltac:(lia)))) Stop Pay) as More.
 pose proof (ready_higher k 0 _ (S (k-7)) _ (S h) K ltac:(lia) (fourth_facts k (k-7) ltac:(lia)) ltac:(auto)) as Ready4.
 change (readyRow (profile k 0) (amount k 0) 3 (limitAt (profile k 0) (amount k 0) (S h)) (S h)) in Ready4.
 rewrite (limit_eq _ _ _ _ More) in Ready4.
 exact (retry_more _ _ 3 _ _ T More Ready4 (proj1 Stop) Pay).
Qed.
