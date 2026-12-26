From L3 Require lin3e257_budget lin3e344_last lin3e344_word lin3e345_class.
From Coq Require Import List Arith NArith ZArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e283_live.DatedInv lin3e259_block.currentR lin3e137_cnt.cntA lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e318_path.at_choice lin3e316_turn.changed lin3e316_place.place_guard.
Local Opaque lin3e323_base.RootInv lin3e327_plan.five_plan lin3e108_l1s.trlN lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e259_block.indexAt lin3e259_block.waitingAt lin3e96_ind.Lres lin3e326_suffix.last_left.
Local Opaque lin3e334_record.emitted lin3e324_schedule.prefix5.
Local Opaque lin3e96_ind.nnL lin3e330_generate.start_gap lin3e330_generate.generated lin3e108_l1s.trlG lin3e94_trunc.TrS.
From L3 Require Import lin3e344_last lin3e344_word lin3e345_class.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque lin3e338_stack.tail5 lin3e338_stack.all6 lin3e337_keep.Keep lin3e337_keep.leftover lin3e337_keep.rest_row lin3e316_place.behind lin3e341_back.Back.
Definition HighB P (v:lin3e257_budget.fields) :=
 let '(_,_,_,y):=v in match y with Some b=>frozen_high P b | _=>False end.
Lemma both_high P v : HighA P v -> HighB P v -> Charges P v.
Proof. destruct v as [[[n G] [a|]] [b|]]; intros A B;try contradiction;exact (conj A B). Qed.
Local Opaque lin3e206_single.single lin3e338_stack.all6 lin3e316_place.behind lin3e338_six.below_six lin3e336_front.rest_classes lin3e343_return.PaidBack Charges.
