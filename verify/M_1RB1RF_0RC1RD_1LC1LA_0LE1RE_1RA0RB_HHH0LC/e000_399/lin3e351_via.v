From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e202_blank lin3e202_five lin3e221_start lin3e229_window lin3e236_fresh lin3e241_size lin3e243_affine lin3e243_cycle lin3e243_place lin3e243_range lin3e243_rear lin3e245_window lin3e246_five lin3e246_stop lin3e248_guard lin3e249_size lin3e250_five lin3e350_via lin3e351_back lin3e351_fee lin3e351_resume lin3e351_track lin3e40_l3 lin3e93_sweep lin3e9_inv.
From Coq Require Import List Arith NArith ZArith Lia String.
From L3 Require Import lin3e236_fresh lin3e241_size lin3e243_rear.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle lin3e93_sweep lin3e246_stop lin3e246_five lin3e202_five lin3e249_size lin3e221_start lin3e243_range lin3e202_blank lin3e40_l3 lin3e243_place lin3e243_affine lin3e229_window lin3e243_cycle lin3e9_inv lin3e245_window lin3e248_guard lin3e250_five.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 odd4.
Local Opaque lin3e245_fire.fourthSize FourthState lin3e246_phase.stoppedOdd lin3e247_contact.edge5 lin3e249_cross.sent5 lastV.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 odd4 lin3e245_fire.fourthSize FourthState lin3e249_cross.sent5 lastV lin3e250_gaps.reset3 lin3e244_five.both3 lin3e244_loop.Stack3.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 odd4 lin3e245_fire.fourthSize lastV lin3e244_five.both3 lin3e244_loop.Stack3 level5child.
Local Opaque lin3e251_deposit.front4 lin3e251_loaded.fill3 shift3 lin3e251_loop.rebuilt3 lin3e251_action.stored4.
Local Opaque lin3e253_merge.advance4 lin3e253_link.Linked4 lin3e252_amount.budget4 lin3e253_space.waiting4 lin3e253_transfer.update4 lin3e253_start.seed4 lin3e252_class.allows4.
Local Opaque lin3e251_deposit.front4 lin3e251_loaded.fill3 shift3 lin3e251_loop.rebuilt3 lin3e251_action.stored4 lin3e251_size.scale256.
Local Opaque lin3e253_merge.advance4 lin3e253_link.Linked4 lin3e252_amount.budget4 lin3e253_space.waiting4 lin3e253_transfer.update4 lin3e253_start.seed4 lin3e252_class.allows4 lin3e254_series.series4 lin3e254_affine.shift4.
From L3 Require Import lin3e351_resume lin3e351_fee lin3e351_back lin3e351_track lin3e350_via lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque tracked5 returning.
Lemma row_five : row_res 5.
Proof.
 change (forall y,(y mod mZ 12=c3h 5 -> y mod 4=3)%Z).
 assert (E:mZ 12=67108864%Z) by (vm_compute;reflexivity).
 assert (F:c3h 5=64170367%Z) by (vm_compute;reflexivity).
 rewrite E,F. intros y H. lia.
Qed.
Definition At128 L src r y g Rt c :=
 series3 5 r 32 /\ (p4 (odd4 1)<=Z.of_nat y<=10*p4 (odd4 1))%Z /\
 ((16*p4 (odd4 1)<=Z.of_nat g)%Z /\ g<=N.to_nat rear) /\ far3 1 g lin3e202_blank.beyond=den Rt 0inf /\
 ThirdLoop 1 count5 64 113 26 6 L Rt (shift3 5 1 r) (zone3 5 (freshL [] y)) c /\
 src -[L3]->+ c.
Theorem via256 L src r y g Rt c :
 At128 L src r y g Rt c ->
 exists R a dst, At256 L src R r y a dst /\
 (Z.of_N a mod 4=(Z.of_nat y+Z.of_nat g+1) mod 4)%Z.
Proof.
 intros (F & Y & (G & Cap) & E & Start & P).
 destruct (climb_contact 1 count5 64 113 26 6 L Rt r 32 y c 2 3 3 four_lifts front_lifts
    (Nat.le_trans 248 256 count5 ltac:(clear;lia) room256)
    window128_long (le_n _) ltac:(clear;lia) ltac:(clear;lia) F Y Start) as (mid & Run & T).
 rewrite <- E in T.
 unfold lin3e202_blank.beyond in T. rewrite lastV_eq in T.
 pose proof (fifth_space g G Cap) as Gap.
 destruct (track5 1 count5 112 209 50 12 L r y 3 g lastV mid last_scale Gap T)
   as (out & Walk & V).
 pose proof (return_track 1 count5 112 209 50 12 L r y 3 g lastV out 32 3
   row_five ltac:(clear;lia) F front_lifts Y last_scale (proj2 Gap) V) as B.
 destruct (resume_track g 1 count5 112 209 50 12 L r 32 y 3 lastV out 2
   ltac:(clear;change (7<=248);lia) eq_refl room256 window248 ltac:(clear;lia)
   F (proj1 Y) B) as (R & a & dst & Rear & Bounds & Cong & Finish & Next).
 exists R,a,dst. split;[|exact Cong].
 exact (conj Rear (conj Bounds (conj Next (progress_trans _ _ _ _
   (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ P Run) Walk) Finish)))).
Qed.
