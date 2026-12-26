From L3 Require lin3e20_zone lin3e227_upper lin3e230_cost lin3e297_threshold lin3e318_three lin3e41_fin lin3e41_tow lin3e437_six lin3e514_deficit lin3e525_tick lin3e550_first lin3e554_source lin3e565_seed lin3e565_tail lin3e566_core lin3e566_stream lin3e570_row lin3e570_slots lin3e572_depth lin3e572_real lin3e572_step lin3e573_guard lin3e577_block lin3e597_cut lin3e597_fund lin3e597_link lin3e767_shift lin3e768_prior lin3e768_room lin3e769_hit lin3e769_ready.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e514_deficit.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e20_zone lin3e41_tow lin3e550_first lin3e570_row lin3e570_slots lin3e525_tick lin3e572_step lin3e230_cost lin3e565_seed lin3e437_six lin3e597_fund lin3e597_cut lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source lin3e573_guard lin3e572_depth lin3e566_core lin3e566_stream lin3e577_block lin3e597_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e634_seed.next_input.
From L3 Require Import lin3e767_shift lin3e577_block lin3e597_link lin3e297_threshold lin3e566_stream lin3e566_core lin3e570_slots.
Local Open Scope nat_scope.
Local Opaque rowPrice rowGap feeAt.
From L3 Require Import lin3e318_three lin3e514_deficit lin3e768_prior lin3e767_shift lin3e768_room lin3e769_ready lin3e769_hit.
Local Open Scope nat_scope.
Definition readyGates d r y :=
 let h:=thirdLength y in let t:=thirdDate h in
 let P:=dP d in let x:=rowPrice d r y in
 let g:=feeAt d r t in let gf:=savedAt d r t (rowGap d r h) in
 slotReady P x g /\ (0<=thirdGap P gf)%Z /\
 (0<=tollL (Pnx P)<=further P x g gf)%Z.
Lemma shift_gates k x y :
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in
 let h:=thirdLength y in let t:=thirdDate h in
 7<=k -> firstPrice k x -> thirdLimit k x y -> y<thirdLength x -> y=t+3 ->
 rapid d -> shiftedPrice (dP d) (rowPrice d r y) ->
 readyGates d r y.
Proof.
 intros d r h t K X Y J E Rap Band.
 destruct (regular_third_link k x y (nextHeight k+3) K X Y (le_n _))
   as (_ & _ & _ & Size & _ & _ & _ & _ & Pay & _).
 assert (A:widePaid d r h) by exact (Pay _ (le_n _)).
 assert (D:t=localDate (S h)) by apply date_three.
 assert (F:threePaid d r h).
 { intros i I. change (rowFund (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) i).
   rewrite (start_regular k x ltac:(lia) X).
   exact (proj2 (fund_regular k x y i ltac:(lia) X Y ltac:(lia)) ltac:(lia)). }
 destruct Rap as (L & Kap & _).
 assert (Low:(4*4^Z.of_nat (dP d)<=rowPrice d r y)%Z).
 { pose proof (proj1 Band). lia. }
 assert (Pos:(0<=rowPrice d r y)%Z).
 { pose proof (Z.pow_nonneg 4 (Z.of_nat (dP d)) ltac:(lia)). lia. }
 assert (Eq:y=localDate (S h)+3) by lia.
 destruct (extend_ready d r h Size A F ltac:(rewrite <-Eq;exact Pos)) as [Ready Room].
 unfold readyGates. cbv zeta. fold h t. split.
 - assert (U:t mod 4=1).
   { unfold t,thirdDate. rewrite Nat.add_mod by lia.
     replace (4*h) with (h*4) by lia. rewrite Nat.mod_mul by lia. reflexivity. }
   rewrite E in Band |- *.
   change (shiftedPrice (Pnx (upstairs k)) (rowPrice (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) (t+3))) in Band.
   change (slotReady (Pnx (upstairs k)) (rowPrice (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) (t+3))
     (feeAt (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) t)).
   rewrite (start_regular k x ltac:(lia) X) in Band |- *.
   exact (shift_ready k x y t K X Y (eq_sym E) J U Band).
 - rewrite D. split;[exact Room|]. split.
   + exact (proj2 (costs_positive _ (proj2 (proj2 Size)))).
   + rewrite Eq in Low |- *. exact (last_toll d r h L Kap (fourth_cap k K) Ready Low).
Qed.
