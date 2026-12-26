From L3 Require lin3e41_fin lin3e41_tow lin3e437_six lin3e525_tick lin3e550_first lin3e554_source lin3e565_seed lin3e565_tail lin3e566_core lin3e566_law lin3e566_stream lin3e566_weight lin3e570_block lin3e570_row lin3e570_slots lin3e572_depth lin3e572_real lin3e572_step lin3e573_guard lin3e574_hit lin3e577_block lin3e584_plan lin3e584_row lin3e597_cut lin3e597_fund lin3e597_link lin3e768_prior lin3e771_clock.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e584_row lin3e584_plan lin3e550_first lin3e570_row lin3e570_slots lin3e525_tick lin3e572_step lin3e565_seed lin3e570_block lin3e566_law lin3e437_six lin3e597_fund lin3e597_cut lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source lin3e573_guard lin3e572_depth lin3e566_core lin3e566_stream lin3e566_weight lin3e577_block lin3e574_hit lin3e597_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount lin3e634_seed.next_input.
From L3 Require Import lin3e577_block lin3e597_link lin3e566_stream lin3e566_core lin3e570_slots.
Local Open Scope nat_scope.
Local Opaque rowPrice rowGap feeAt.
From L3 Require Import lin3e768_prior lin3e566_weight lin3e577_block lin3e584_row lin3e584_plan lin3e570_row lin3e570_block lin3e572_step lin3e574_hit.
Local Open Scope nat_scope.
Lemma final_group k x y :
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in
 let h:=thirdLength y in let t:=thirdDate h in
 7<=k -> firstPrice k x -> thirdLimit k x y -> y<thirdLength x -> y=t+3 ->
 (0<=rowPrice d r y)%Z ->
 forall i,i<=h -> rowReady d r i.
Proof.
 intros d r h t K X Y J E Band.
 destruct (regular_third_link k x y (nextHeight k+3) K X Y (le_n _))
   as (_ & _ & _ & Size & _ & _ & _ & _ & Pay & _).
 assert (A:widePaid d r h) by exact (Pay _ (le_n _)).
 assert (D:t=localDate (S h)) by apply date_three.
 assert (F:threePaid d r h).
 { intros i I. change (rowFund (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) i).
   rewrite (start_regular k x ltac:(lia) X).
   exact (proj2 (fund_regular k x y i ltac:(lia) X Y ltac:(lia)) ltac:(lia)). }
 assert (Pos:(0<=rowPrice d r y)%Z) by exact Band.
 assert (Eq:y=localDate (S h)+3) by lia.
 destruct (extend_ready d r h Size A F ltac:(rewrite <-Eq;exact Pos)) as [Ready Room].
 intros i I. destruct (Nat.eq_dec i h) as [->|N];[exact Ready|].
 assert (Succ:S i<=h) by lia.
 exact (wide_ready d r i Size (Pay i I) (Pay (S i) Succ)).
Qed.
From L3 Require Import lin3e771_clock.
Local Open Scope nat_scope.
Local Transparent amount.
Lemma last_input k x y :
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in
 let h:=thirdLength y in let t:=thirdDate h in
 7<=k -> firstPrice k x -> thirdLimit k x y -> y<thirdLength x -> y=t+3 ->
 (0<=rowPrice d r y)%Z ->
 further (dP d) (rowPrice d r y) (feeAt d r t) (savedAt d r t (rowGap d r h)) =
 rowIn (profile k 0) (amount k 0) h.
Proof.
 intros d r h t K X Y J E Band.
 pose proof (final_group k x y K X Y J E Band) as Ready.
 replace (rowPrice d r y) with (rowPrice d r (t+3)) by now rewrite <-E.
 change (sentAt d r t (rowGap d r h)=rowIn (profile k 0) (amount k 0) h).
 unfold t. rewrite date_three,sent_gap by exact (proj1 (proj2 (proj1 (Ready h (le_n _))))).
 change (rowSend d r h=rowIn (profile k 0) (amount k 0) h).
 rewrite (stream_law d r h Ready).
 destruct (fourth_relation k x y K X Y) as [_ [B C]].
 unfold rowIn,childTerm. rewrite B,C. fold d.
 assert (E0:amount k 0=nextBase d r).
 { change (nextBase (highD k) (thirdValue k 0)=nextBase (highD k) (nextBase (secondD k) (initialUpper k))).
   now rewrite (start_regular k x ltac:(lia) X). }
 now rewrite E0.
Qed.
