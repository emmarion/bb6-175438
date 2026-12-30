(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle d25_to_s5_absorb e107_to_e472_return e108_to_xv8_fall e110_to_e766_turn e111_conv_to_int
 e122_to_i44_rear e126_to_e402_gate e131_to_f79_base e134_to_i06_rear e15_to_e17_bval e17_to_e54_endl e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact
 e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e478_to_e478_gen e516_to_e581_gate
 e556_to_i44_tape e573_to_e601_four e623_to_w03_size e702_to_xd9_head e724_to_xv5_poly e726_to_xu2_inst e768_to_ya5_kstop e772_bounds_to_bounds
 e774_to_e775_base e774_to_xu9_res e84_to_e734_frozen e9_to_e16_pi ex4_to_xp0_read exi_to_xx3_fit f10_to_f10_stage f80_to_xv9_deep
 h95_to_xx3_read v07_to_xw2_touch w58_to_xw2_room xx3_to_yb1_mslot.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation fitF := lin3xx3_fit.fitF.

Module lin3zg_row.
(* On an unpaid row the marker determines the drop.
   The slot supplies a new gap of at least 4^f after the drop. *)
Import lin3r_rules lin3e20_zone lin3e41_tow lin3e227_upper lin3e573_order lin3e594_prefix lin3e716_iter lin3e725_tag lin3f27_link lin3e93_sweep lin3i42_link.
Local Notation AP := lin3e9_unit.AP.
Local Opaque valueAt p4.
Local Transparent savedCount.
Definition rowCore d r (x:nat) : Prop :=
 let P:=dP d in let y:=lin3e570_row.rowPrice d r x in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ lin3e729_row.readyRow d r x /\
 12<=x /\ (y<tollL P)%Z.
Section Row.
Variables (d:ldat) (r:Z) (x:nat).
Hypothesis H : rowCore d r x.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Lemma token_big G : lin3e38_sz.RegSz P -> lin3h101_row.tokenGap P G -> lin3e288_reserve.rich P G.
Proof.
 intros Rg (z & ((Lo & _) & _) & ->). pose proof (lin3e722_gap.paid_space P ltac:(pose proof (proj1 Rg);lia)) as Sp. pose proof (p4_nonneg (Pnx P)) as N0.
 unfold lin3e288_reserve.rich. rewrite Z2N.id by lia. lia.
Qed.
Lemma keep_x (Lo:(dM d<y)%Z) a : canKeep d r (S x+a) (savedCount d r (S x) (x/2) a).
Proof.
 pose proof H as (_ & Pl & Rd & _). pose proof (proj1 Pl) as V.
 pose proof (lin3e729_row.lands _ _ _ V Rd) as Du. destruct Rd as (L & Rp & _ & Mk).
 exact (lin3e766_growth.restart_visits d r x V L Rp Du Mk Lo a).
Qed.
Section Lean.
Hypothesis Past : (AP P<y)%Z.
Hypothesis Ev0 : x mod 2=0 -> (867*4^Z.of_nat P<=100*y)%Z.
Hypothesis Early : forall a,1<=a<x -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a).
Theorem slot_ok f : lin3xx3_fit.floorOK P f -> let '(_,G,a,b):=lin3e729_caller.returnFields d r x in
 (p4 f<=Z.of_N G-4*(tollL P-y)-12<=64*p4 (Pnx P))%Z /\ lin3xv4_read.slotRead P G a b.
Proof.
 intro Fo. pose proof H as (R & Pl & (L & _) & X12 & Tl). pose proof Ev0 as Ev.
 assert (L2:(2<=dlam d)%Z) by lia. pose proof (proj1 (proj2 Pl)) as D4. pose proof (proj1 R) as Rs.
 set (j:=lin3e565_tail.thirdLength x).
 destruct (lin3e565_tail.third_tail x ltac:(lia)) as (T1 & T2).
 set (s:=x-lin3e565_seed.thirdDate j).
 assert (Es:x=lin3e565_seed.thirdDate j+s) by (unfold s,j;lia).
 assert (S3:s<=3) by (unfold s,j;lia).
 destruct (lin3w12_rowg.slot_any d r j s x R D4 L2 S3 Es Early) as (Bg & Fb).
 refine (lin3xx4_read.gap_fits P f y _ Rs Fo (conj Past Tl) Bg (f_equal snd Fb) _).
 pose proof (Nat.div_mod_eq x 2). pose proof (Nat.mod_upper_bound x 2 ltac:(lia)). clearbody s.
 destruct s as [|[|[|[|s]]]];[| | | |exfalso;lia].
 - rewrite Nat.add_0_r in Es. rewrite Es,lin3i09_fee.fields_none. exact I.
 - rewrite (lin3e767_fund.phase_one d r x ltac:(change (x=S (lin3e565_seed.thirdDate j));lia)).
   apply Ev. unfold lin3e565_seed.thirdDate in Es. lia.
 - rewrite Es,lin3i09_fee.fields_word. apply (lin3xt2_even.middle_big P _ R).
   apply Early. unfold lin3e565_seed.thirdDate in *. lia.
 - rewrite (lin3e768_prior.phase_three d r x Es).
   apply Ev. unfold lin3e565_seed.thirdDate in Es. lia.
Qed.
End Lean.
End Row.
End lin3zg_row.

Module lin3xw4_even.
(* At an even unpaid date the fee is the same as at an odd
   date of the root. *)
Import lin3r_rules lin3e41_tow lin3i42_link.
Definition evenRow d r (x:nat) : Prop :=
 lin3zg_row.rowCore d r x /\ x mod 2=0 /\
 forall a,1<=a<x -> lin3e722_price.earlyPrice (dP d) (lin3e570_row.rowPrice d r a).
Section Fee.
Variables (d:ldat) (r:Z) (x:nat).
Hypothesis H : evenRow d r x.
(* The two prices belong to the preceding two dates whenever the older word is present. *)
Local Notation P := (dP d).
Local Notation t := (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)).
Local Notation y u := (lin3e570_row.rowPrice d r u).
Theorem slot_fee : exists j g b,
 lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some g,b) /\
 lin3xv7_root.slotPrice P (y (x-2)) (y (x-1)) g b.
Proof.
 pose proof H as ((RA & Pl & (L & _) & X12 & _) & Ev & Early).
 pose proof (proj1 RA) as Rg. pose proof (proj1 (proj2 Pl)) as D4.
 assert (L2:(2<=dlam d)%Z) by lia.
 set (i:=lin3e565_tail.thirdLength x) in *.
 assert (Date:x=S t \/ x=t+3).
 { pose proof (lin3e565_tail.third_tail x ltac:(lia)). unfold lin3e565_seed.thirdDate in *.
   pose proof (Nat.div_mod_eq x 2). lia. }
 destruct Date as [E|E].
 - destruct (lin3w12_rowg.slot_any d r i 1 x RA D4 L2 ltac:(lia) ltac:(unfold i;lia) Early) as (Bg & Fb).
   rewrite (lin3e767_fund.phase_one d r x E) in Bg,Fb|-*.
   cbn [lin3i42_link.botOKG lin3i42_link.botG fst snd] in Bg,Fb. destruct Bg as (_ & _ & _ & A).
   injection Fb as Rn. do 3 eexists. split;[reflexivity|].
   refine (lin3xv7_root.held_end P (lin3e566_stream.rowGap d r i) (lin3e570_row.rowPrice d r t)
     Rg _ (proj1 (Early t ltac:(lia))) (proj2 A) Rn).
   apply ((lin3zg_row.token_big d) _ Rg). apply (lin3i49_form.token_row d r i RA D4 L2).
   intros a Ha. apply Early. unfold i in *. lia.
 - destruct (lin3w12_rowg.slot_any d r i 3 x RA D4 L2 (le_n _) E Early) as (Bg & _).
   rewrite (lin3e768_prior.phase_three d r x E) in Bg|-*.
   cbn [lin3i42_link.botOKG] in Bg. destruct Bg as (_ & _ & Pair).
   replace (x-2) with (S t) by lia. replace (x-1) with (S (S t)) by lia.
   do 3 eexists. split;[reflexivity|].
   split;[reflexivity|]. split;[apply Early;lia|]. split;[apply Early;lia|exact Pair].
Qed.
End Fee.
End lin3xw4_even.
