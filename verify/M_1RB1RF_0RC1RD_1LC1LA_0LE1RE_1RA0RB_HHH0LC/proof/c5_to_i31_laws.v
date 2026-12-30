(* 2 former files, each a module of its old name. *)
From L3 Require lin3e540_visit.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import c5_to_f84_kind d0_to_e18_cycle e0_to_e0_fastphi e121_to_e202_path e134_to_i06_rear e137_to_e293_walk e197_to_e356_size e206_to_e482_bill
 e206_to_e618_low e210_to_e690_price e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv
 e270_to_e615_leaf e27_to_e38_up e28_to_e28_merge e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor
 e39_to_w48_pow e407_to_e490_ten e40_to_e273_merge e415_to_e415_join e445_to_i49_final e494_to_h10_route e495_to_e498_short e540_to_e559_prefix e508_to_e510_size e50_to_e87_run e53_to_e231_rear
 e558_to_e583_call e573_to_e601_four e59_to_f07_parent e595_to_e595_mass e595_to_e595_range e89_to_e493_accept h17_to_x17_mark.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h16_open.
Import lin3e227_relay lin3e223_place lin3e221_loop lin3e226_space lin3e230_fire lin3e233_mark lin3e201_apply lin3e506_start lin3e526_stop lin3e41_tow
 lin3e20_zone lin3e35_kap lin3e257_budget lin3e219_path lin3e197_dash lin3e224_cross lin3e226_train lin3e225_path lin3h15_e505_step lin3h15_e525_plan.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Lemma opening_sizes n : let e:=exitSize n in let j:=third (level n) in
 12<=e /\ e+20<=j /\ scales3 j (e-2).
Proof.
 destruct (lin3e201_apply.sizes n) as (T & E & _). pose proof (lin3e219_path.depth_formula n) as D.
 cbv zeta. unfold scales3,third,exitSize,trainExit,qHigh,childP,upperP,Pnx,PK,level,lin3e197_dash.wide in *. lia.
Qed.
End lin3h16_open.

Module lin3i28_link.
Import lin3r_rules lin3e221_loop lin3e93_sweep lin3e583_four lin3e572_start lin3e20_zone lin3e223_place lin3e34_tr lin3h22_values
 lin3e41_fin lin3h32_rows lin3h09_side lin3h12_route lin3e230_fire lin3h15_e505_step lin3e233_train lin3e242_limit lin3e226_space
 lin3e227_start lin3h05_origin lin3e137_cnt lin3e92_crossz lin3e233_mark lin3e41_tow lin3h11_token lin3h16_open lin3e521_scale
 lin3h12_join lin3h17_base lin3h17_limit lin3h16_e513_seed lin3e536_flow lin3e508_dist lin3e213_train lin3e570_row lin3h56_five
 lin3e537_cross lin3e583_five lin3e583_block lin3i25_sizes lin3e636_base lin3e631_shape.
Local Open Scope nat_scope.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Notation irrFar := lin3h09_side.irrFar.
Local Opaque lin3h15_e504_hist.due lin3h22_values.amountAt.
Section Link.
Variable n:nat.
Local Notation ka := (level n).
Local Notation e := (lin3e226_space.exitSize n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation E := (lin3e226_space.exitSize n+third (level n)+3).
Local Notation lineAmount := (@lin3h15_e504_hist.due true ka).
Local Notation rowK D z := (@lin3h52_root.rowD true ka D z).
(* The register at the first short exit determines a narrow seed.
   The seven visits after this exit make the root ready to call it. *)
Lemma opening_seed (K:5<=ka) y :
 (p4 e<=Z.of_nat y<=16*p4 e)%Z ->
 exists v, narrowSeed C v /\
  routeActionsD (upperP ka) lineAmount 0 11 true e (zStart ka y) false E (rowK 4 (singleton C v)).
Proof.
 intro Y. destruct (opening_sizes n) as (H & SG & Sc).
 replace E with (lin3e366_train.sizeD (third ka) (e-2)) by (unfold lin3e366_train.sizeD,z3;lia).
 refine (root_seed true n y e ltac:(lia) (lin3h68_root.origin_early true ka 11 ltac:(lia) ltac:(lia)) Sc _ _).
 - change (third ka) with (S C) in SG |- *. unfold spacing,priceHeight,PEof,z3. lia.
 - exact (@lin3e595_stop.opening true n y e ltac:(lia)
     (lin3h68_root.origin_early true ka 3 ltac:(lia) ltac:(lia)) ltac:(unfold lin3e372_range.shortScale;lia) Y).
Qed.

Definition charged res f tail : account :=
 fun a h Q z c=>exists g,g<=f /\ creditAt res h g /\ irrFar n a h g tail Q z c.
Lemma charged_step tail f res m h : roomAtO true n m -> h+3<=res ->
 canStep irregularFees (upperP ka) lineAmount m h (charged res f tail).
Proof.
 intros Room Cap Q a u z b w t c J Bound One (g & L & Credit & Ready).
 rewrite (@lin3h15_e525_plan.amount_at true) in One.
 destruct (lin3h13_start.stepY n tail res Q a u g z b w t c
    (lin3e614_run.earlier_roomO true n Q m ltac:(lia) Room) ltac:(lia) Credit One Ready)
   as (g' & dst & Run & End & Le & Inv).
 exists dst. split;[exact Run|]. exists g'. exact (conj (Nat.le_trans _ _ _ Le L) (conj Inv End)).
Qed.

(* The first payment changes the train according to its actual
   kind. Its one possible extra cell fits by the strict upper bound. *)
Lemma charged_pay M m f res v r0 X kd hd bb st :
 let h:=farE e C (S M) in let p:=farX e C (S M) in let e1:=2+v+p in
 M+5<=5*lin3e35_kap.P0K ka -> roomAtO true n m -> h+3<=res ->
 lin3e249_guard.scales5 p v -> (Z.of_nat f<p4 (p-3))%Z ->
 lin3e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 2*rowP C (S M)+9<=e1 -> e1+5<=Pnx (rowP C (S M)) ->
 canPay (upperP ka) lineAmount m
   (lin3zh2_arm.firstDeal (rowP C M) (returnKind kd) (returnWidth kd e1))
   (charged res f (lin3f07_parent.endTail st) true h) (freeAtO true n).
Proof.
 intros h p e1 HP Room Cap K5 Top Mg Kn Lo Hi Q z J wf c
   (d & ds & s & ss & Ed & Short & Ej & Ez & Ew) (g & Le & Credit & _ & Rear & Tail & Ready).
 rewrite Ez in Ready. rewrite (@lin3h15_e525_plan.amount_at true) in Short,Ew.
 change (lin3e279_rows.child_size (d::ds)=S (rowP C (S M))) in Ej.
 assert (Pos:1<=v) by (destruct K5 as ((V10 & _) & _);clear - V10;lia).
 unfold lin3h09_side.farSide in Tail. rewrite (lin3h23_blank.short_tail _ _ _ _ _ _ _ _ _ Pos Mg Kn) in Tail.
 pose proof (lin3h21_fail.fail_shortK n Q d ds s ss c (h-2) (lin3h23_blank.shortGap kd g) v kd) as FS.
 cbv zeta in FS. rewrite Ej in FS.
 change (3+z3 (S (rowP C (S M))) (h-2)) with p in FS.
 pose proof (exit_ten n) as Big. pose proof (proj1 (farE_balance e C (S M) ltac:(lia))) as Low. fold h in Low.
 replace (S (S (h-2))) with h in FS by lia.
 assert (Band:(2*p4 (h-2)<=Z.of_nat g /\ Z.of_nat g<p4 (z3 (S (rowP C (S M))) (h-2)))%Z).
 { pose proof (lin3e599_cross.cross_budget _ _ _ Cap Credit) as Reserve.
   rewrite lin3h13_start.power_unit in Reserve.
   pose proof (quad_le (h-2) h ltac:(lia)). pose proof (quad_pos h).
   change p with (3+z3 (S (rowP C (S M))) (h-2)) in Top. rewrite Nat.add_comm,Nat.add_sub in Top. lia. }
 destruct (FS Ed (proj2 (level_rows n M HP)) K5 ltac:(destruct kd;cbn [lin3h23_blank.shortGap];clear - Band;lia)
    (lin3e614_run.earlier_roomO true n Q m ltac:(lia) Room) Short (ex_intro _ Rear (conj Tail Ready)))
   as (a & dst & _ & Paid & Hit & T & Suffix & Done).
 exists a,T,dst. split;[exact (lin3i32_birth.large_return (rowP C M) kd e1 a Lo Hi Paid)|].
 rewrite Ew. exact (conj Suffix (conj Hit Done)).
Qed.
End Link.
End lin3i28_link.
