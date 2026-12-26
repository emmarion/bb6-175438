From L3 Require lin3e288_reserve lin3e41_tow lin3e525_tick lin3e550_first lin3e565_seed lin3e565_tail lin3e566_stream lin3e570_row lin3e572_depth lin3e572_real lin3e573_guard lin3e577_block lin3e597_cut lin3e597_link lin3e729_caller.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e550_first lin3e570_row lin3e525_tick lin3e288_reserve lin3e565_seed lin3e597_cut lin3e565_tail lin3e572_real lin3e573_guard lin3e572_depth lin3e729_caller lin3e566_stream lin3e577_block lin3e597_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e634_seed.next_input.
From L3 Require Import lin3e577_block lin3e597_link.
Local Open Scope nat_scope.
Definition slotFee d r y :=
 let h:=thirdLength y in let v:=thirdDate h in
 hold (dP d) (rowGap d r h) (rowPrice d r v).
Lemma phase_one d r y :
 y=S (thirdDate (thirdLength y)) ->
 returnFields d r y=(S (thirdDate (thirdLength y)/2),sixGap (dP d),Some (slotFee d r y),None).
Proof.
 intro H. unfold returnFields. cbv zeta.
 replace (y-thirdDate (thirdLength y)) with 1 by lia. reflexivity.
Qed.
Lemma phase_rich k x y :
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in
 7<=k -> firstPrice k x -> thirdLimit k x y ->
 rich (dP d) (rowGap d r (thirdLength y)).
Proof.
 intros d r K X Y.
 destruct (regular_third_link k x y (nextHeight k+3) K X Y (le_n _))
   as (_ & _ & _ & Size & _ & _ & _ & _ & Pay & _).
 exact (wide_rich _ _ _ Size (Pay _ (le_n _))).
Qed.
