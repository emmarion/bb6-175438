From L3 Require lin3e20_zone lin3e230_cost lin3e41_fin lin3e41_tow lin3e437_six lin3e514_deficit lin3e550_first lin3e554_source lin3e565_seed lin3e565_tail lin3e566_core lin3e566_stream lin3e570_block lin3e570_row lin3e570_slots lin3e572_depth lin3e572_real lin3e572_step lin3e573_guard lin3e577_block lin3e597_cut lin3e597_fund lin3e597_link lin3e768_prior lin3e769_ready lin3e772_hit.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e514_deficit.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e550_first lin3e570_row lin3e570_slots lin3e572_step lin3e230_cost lin3e565_seed lin3e570_block lin3e437_six lin3e597_fund lin3e597_cut lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source lin3e573_guard lin3e572_depth lin3e566_core lin3e566_stream lin3e577_block lin3e597_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e634_seed.next_input.
From L3 Require Import lin3e577_block lin3e597_link lin3e566_stream lin3e566_core lin3e570_slots.
Local Open Scope nat_scope.
Local Opaque rowPrice rowGap feeAt.
From L3 Require Import lin3e514_deficit lin3e768_prior lin3e769_ready lin3e772_hit.
Local Open Scope nat_scope.
Lemma margin_gates k x y :
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in
 let h:=thirdLength y in let t:=thirdDate h in
 7<=k -> firstPrice k x -> thirdLimit k x y -> y<thirdLength x -> y=t+3 ->
 (dM d<rowPrice d r y)%Z -> hitBand (dP d) (rowPrice d r y) ->
 slotReady (dP d) (rowPrice d r y) (feeAt d r t) /\
 (0<=thirdGap (dP d) (savedAt d r t (rowGap d r h)))%Z.
Proof.
 intros d r h t K X Y J E Excess Band.
 destruct (regular_third_link k x y (nextHeight k+3) K X Y (le_n _))
   as (_ & _ & _ & Size & _ & _ & _ & _ & Pay & _).
 assert (A:widePaid d r h) by exact (Pay _ (le_n _)).
 assert (D:t=localDate (S h)) by apply date_three.
 assert (F:threePaid d r h).
 { intros i I. change (rowFund (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) i).
   rewrite (start_regular k x ltac:(lia) X).
   exact (proj2 (fund_regular k x y i ltac:(lia) X Y ltac:(lia)) ltac:(lia)). }
 assert (Pos:(0<=rowPrice d r y)%Z) by exact (proj1 Band).
 assert (Eq:y=localDate (S h)+3) by lia.
 destruct (extend_ready d r h Size A F ltac:(rewrite <-Eq;exact Pos)) as [Ready Room].
 split.
 - assert (U:t mod 4=1).
   { unfold t,thirdDate. rewrite Nat.add_mod by lia.
     replace (4*h) with (h*4) by lia. rewrite Nat.mod_mul by lia. reflexivity. }
   assert (Less:(rowPrice d r (S t)<=rowPrice d r y)%Z).
   { exact (Z.le_trans _ _ _ (proj2 (price_bounds d r (S t) (F (S t) ltac:(lia)))) (Z.lt_le_incl _ _ Excess)). }
   rewrite E in Band,Less |- *.
   change (hitBand (Pnx (upstairs k)) (rowPrice (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) (t+3))) in Band.
   change (slotReady (Pnx (upstairs k)) (rowPrice (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) (t+3))
     (feeAt (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) t)).
   unfold r,d in Less. cbv beta iota zeta delta [thirdData desc base] in Less.
   rewrite (start_regular k x ltac:(lia) X) in Band,Less |- *.
   exact (margin_slot k x y t K X Y (eq_sym E) J U Less Band).
 - rewrite D. exact Room.
Qed.
