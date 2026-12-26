From BusyCoq Require Individual62 TM.
From L3 Require lin3e328_opening lin3e329_single lin3e330_five lin3e332_result lin3e334_five lin3e338_segment lin3e338_stack lin3e342_mix lin3e342_mix_run lin3e344_last lin3e345_high lin3e345_join lin3e345_join_run lin3e346_dated lin3e349_entry lin3e349_prepare lin3e358_cover lin3e358_tail lin3e395_tail lin3e406_band lin3e406_cover lin3e406_tail.
From Coq Require Import List Arith NArith ZArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e328_opening.
Import ListNotations.
From L3 Require Import lin3e406_tail.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e283_live.DatedInv lin3e259_block.currentR lin3e137_cnt.cntA lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e318_path.at_choice lin3e316_turn.changed lin3e316_place.place_guard.
Local Opaque lin3e323_base.RootInv lin3e327_plan.five_plan lin3e108_l1s.trlN lin3e137_cnt.cntA.
From L3 Require Import lin3e329_single lin3e330_five.
Local Open Scope nat_scope.
Local Opaque lin3e259_block.indexAt lin3e259_block.waitingAt lin3e96_ind.Lres lin3e326_suffix.last_left.
Local Opaque lin3e334_record.emitted lin3e324_schedule.prefix5.
Local Opaque lin3e96_ind.nnL lin3e330_generate.start_gap lin3e330_generate.generated lin3e108_l1s.trlG lin3e94_trunc.TrS.
From L3 Require Import lin3e334_five lin3e338_stack lin3e338_segment lin3e332_result lin3e342_mix lin3e344_last lin3e345_high lin3e345_join lin3e346_dated lin3e349_entry lin3e349_prepare.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque lin3e206_single.single all6 lin3e316_place.behind lin3e338_six.below_six lin3e336_front.rest_classes lin3e343_return.PaidBack Charges.
From L3 Require Import lin3e358_cover lin3e358_tail lin3e395_tail lin3e406_cover lin3e406_band.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Theorem tag640 R0 r v g xs a src :
 c0 -[L3]->+ src -> Horizon R0 r v g xs a src -> (Z.of_nat g mod 4=0)%Z ->
 tagged_sweep.
Proof.
 intros Start H0 M.
 destruct (good_entry R0 r v g xs a src Start H0 M) as (Rt & top & dst & Run & D & V & T).
 pose proof (frozen144 bottom5 Rt top dst D V) as H.
 pose proof (charge144 bottom5 Rt top dst D) as A.
 destruct (lin3e345_join_run.at_payment Rt top dst Run D) as (c & R & st & es & ts & B & Six & P & S1).
 pose proof (both_high _ _ A H) as C.
 pose proof (ends_paid st es ts _ _ B C T) as J.
 destruct (objects5 placed5 R) as (its & Obj & F).
 destruct (marked_sweep 3%Z level_price 2 actualFb 3 g5 [] (runs5 placed5 R) c _ eq_refl S1
  (aligned_mod actualFb _ _ _ Obj F
   (continue_with six_classes (border::final_three) R _ Six
     (lin3e342_mix_run.join_border st es ts Rt final_three J)))) as (k & total & Q & Sw & Price & Cap & Vol & Eq).
 exists k,total. split;[exact (progress_trans _ _ _ _ P Q)|]. split;[exact Sw|].
 split;[exact (conj (binary_price _ _ Price) (cap_sweep (N.to_nat 16411559) actualFb _ ltac:(rewrite N_nat_Z;discriminate) Cap))|].
 split;[exact Vol|exact Eq].
Qed.
