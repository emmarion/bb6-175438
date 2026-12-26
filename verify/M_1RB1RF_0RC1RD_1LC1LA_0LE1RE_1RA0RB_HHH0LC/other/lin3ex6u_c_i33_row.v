From L3 Require lin3e20_zone lin3e213_train lin3e216_room lin3e226_space lin3e227_room lin3e227_upper lin3e233_mark lin3e233_train lin3e242_fall lin3e249_guard lin3e261_birth lin3e271_full lin3e274_return lin3e279_rows lin3e281_clear lin3e288_class lin3e306_contact lin3e306_descend lin3e306_gap lin3e34_tr lin3e41_tow lin3e520_gaps lin3e521_scale lin3e525_tick lin3e526_scan lin3e532_budget lin3e536_flow lin3e537_cross lin3e551_read lin3e552_scan lin3e558_quiet lin3e560_gap lin3e570_lift lin3e570_row lin3e570_slots lin3e572_start lin3e582_path lin3e583_block lin3e583_four lin3e583_lift lin3e614_seed lin3e619_balance lin3e619_guard lin3e619_place lin3e626_direct lin3e626_kind lin3e638_slots lin3e640_stop lin3e93_sweep lin3ex6u_c_h50_bridge lin3ex6u_c_h69_last lin3h12_route lin3h17_e512_turn lin3h17_e546_gate lin3h18_cycle lin3h22_values lin3h30_ladder lin3h40_route lin3h52_chain lin3h61_kind lin3h62_rows lin3h69_last lin3i32_tok lin3i33_row lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e532_budget lin3e93_sweep lin3h12_route lin3e560_gap lin3e582_path lin3e233_mark lin3e233_train lin3e41_tow lin3e281_clear lin3e279_rows.
Import ListNotations.
From L3 Require Import lin3e536_flow lin3e521_scale lin3e306_gap lin3e242_fall lin3e306_contact lin3e520_gaps lin3e226_space lin3e526_scan lin3e288_class lin3h30_ladder lin3e537_cross lin3e271_full lin3e20_zone lin3e34_tr lin3h17_e512_turn lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e216_room lin3e213_train lin3e227_upper.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h40_route lin3e583_four lin3e583_block lin3e583_lift lin3e570_row lin3e570_slots lin3e570_lift lin3e551_read lin3e558_quiet.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation z3 := lin3e233_train.z3.
Local Notation singleton := lin3e572_start.singleton.
Local Notation fresh := lin3e520_gaps.fresh.
Local Notation spacing := lin3e521_scale.spacing.
Local Notation dbHeight := lin3e521_scale.dbHeight.
Local Notation strongPrice := lin3e560_gap.strongPrice.
Local Notation narrowSeed := lin3e536_flow.narrowSeed.
Local Notation loneAdmission := lin3e537_cross.loneAdmission.
Local Notation initialBill := lin3e583_four.initialBill.
Local Notation present := lin3e570_row.present.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Notation creditOf C x v p :=
 (Z.to_nat (lin3e242_fall.credit4 (PEof C) p (lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v))
    (lin3e306_contact.contact_mass C x (lin3e306_descend.left_gap C v)))).
From L3 Require Import lin3e572_start lin3e551_read lin3e558_quiet lin3e552_scan lin3e227_room lin3e288_class lin3i32_tok.
Local Open Scope nat_scope.
Local Notation shortPath := lin3e582_path.shortPath.
Local Notation child_size := lin3e279_rows.child_size.
Local Notation cleared := lin3e281_clear.cleared.
Local Notation scales3 := lin3e233_mark.scales3.
Local Notation scales5 := lin3e249_guard.scales5.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Notation farK := lin3h61_kind.farK.
Local Notation kindCase := lin3h62_rows.kindCase.
Local Open Scope nat_scope.
Local Notation RLk := (@lin3h17_e546_gate.rootLimit true).
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Local Notation directGuard := lin3e626_direct.directGuard.
Local Notation payBand := lin3e626_kind.payBand.
Local Notation nextKind := lin3e626_kind.nextKind.
Local Notation nextSize := lin3e626_kind.nextSize.
Local Notation emptySlots := lin3e570_lift.emptySlots.
Local Notation atTen := lin3e640_stop.atTen.
Local Notation merged := lin3e614_seed.merged.
Local Notation readyPair := lin3e619_place.readyPair.
Local Notation seedRoom := lin3e261_birth.seedRoom.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation routeGate := lin3e583_lift.routeGate.
Local Notation routePaid := lin3e583_block.routePaid.
Local Notation savedWord := lin3e619_balance.savedWord.
From L3 Require Import lin3i33_row.
Lemma rect_less e W x U K U' K' : U'<=U -> K'<=K -> rowRect e W x U K -> rowRect e W x U' K'.
Proof.
 intros HU HK (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert).
 split;[exact HD|]. split;[exact HR|]. split;[exact H4|]. split;[exact Hl|]. split;[exact HW|].
 split;[intros u Hu;apply Hin;lia|]. split;[|exact Hcert].
 intros u k v A B C. apply Htest;lia.
Qed.
Section Merged.
Variables (f:ldat) (W:Z) (x:nat->Z) (U K:nat).
Hypothesis R : rowRect f W x U K.
Hypothesis HU : 9<=U.
Hypothesis HK : 4<=K.
Local Notation P := (dP f).
Local Notation r := (x 0).
Local Notation g := (rowIn f r).
Lemma in_x u : u<=U -> g u=x u.
Proof. intro H. symmetry. exact (lin3ex6u_c_h50_bridge.rect_input f W x U K R u H). Qed.
Definition pairRow (u:Z) : lst :=
 ([g 1],sixGap P,Some (lin3e271_full.train_cost P (g 0) (g 1)),Some (savedWord P (g 0) u)).
Theorem merged_ready (u:Z) (t:nat) :
 5<=P -> P+P+7<=t -> t+3<=Pnx P -> (p4 t<=3*(u-tollL P))%Z -> (u-tollL P<=96*p4 t)%Z ->
 seedRoom f u /\ loneAdmission f (g 0) /\ budgeted f (g 1) [] /\
 readyPair P (g 0) (g 1) u=[lvOf P (pairRow u)] /\
 present f r 2 (readyPair P (g 0) (g 1) u) /\ scanned f (g 2) [g 1] /\
 exitTok P (g 2) (S (Pnx P)) (readyPair P (g 0) (g 1) u)
   (fun a=>[lvOf P (empty_row f (g 2) (pairRow u) a)]).
Proof.
 intros P5 T1 T2 Lo Hi.
 pose proof R as (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert).
 assert (Sd:seedRoom f u) by exact (long_seed f u t HR HD T1 Lo).
 pose proof (lin3ex6u_c_h50_bridge.rect_lone f W x U K R) as LA.
 pose proof (lin3ex6u_c_h50_bridge.rect_fund f W x U K R 1 ltac:(lia) ltac:(change (1/2) with 0;lia)) as [B1 _].
 change (rowList f r 1) with (@nil Z) in B1.
 pose proof (lin3ex6u_c_h69_last.last_placed f W x t (Z.to_N (u-tollL P)) (rect_less f W x U K 2 1 ltac:(lia) ltac:(lia) R)
   P5 LA (conj T1 T2) ltac:(lia) ltac:(lia)) as Cr.
 cbv zeta in Cr. rewrite lin3h69_last.pl_form in Cr.
 rewrite <-(in_x 0 ltac:(lia)) in Cr. rewrite <-(in_x 1 ltac:(lia)),<-(in_x 2 ltac:(lia)) in Cr.
 pose proof (lin3h40_route.carriesR_short _ _ _ _ _ Cr) as Sh.
 destruct Cr as (_ & (S0 & H41 & (Ro & Th & _)) & _).
 split;[exact Sd|]. split;[exact LA|]. split;[exact B1|]. split;[reflexivity|].
 split;[|split;[exact S0|]].
 - apply (lin3e638_slots.armed_present f r u (lastPaid P (g 2) [g 1])).
   split;[exact HR|]. split;[exact Sd|]. split;[exact LA|]. split;[exact B1|]. split;[exact S0|].
   split;[reflexivity|].
   exact (proj1 (lin3e619_guard.pair_route f (g 0) (g 1) _ HR LA B1) Ro).
 - exists f,(@nil ldat),(pairRow u),(@nil lst). split;[reflexivity|]. split;[exact Sh|].
   split;[reflexivity|]. split;[reflexivity|]. intro a. reflexivity.
Qed.
Theorem merged_paid (u:Z) (pk:nat) (a:N) :
 present f r 2 (readyPair P (g 0) (g 1) u) -> scanned f (g 2) [g 1] ->
 payBand pk (S (Pnx P)) (N.to_nat (a-2)) ->
 emptySlots f r 3 (N.of_nat (N.to_nat (a-2))) [lvOf P (empty_row f (g 2) (pairRow u) a)] [].
Proof.
 intros Pr S0 [Y _].
 pose proof R as (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert).
 set (wt:=[lvOf P (empty_row f (g 2) (pairRow u) a)]).
 assert (O:observed P (g 2) (readyPair P (g 0) (g 1) u) wt).
 { unfold readyPair. eapply keeping;[reflexivity|exact (proj1 S0)]. }
 assert (Hs:stocked P (dM f) wt).
 { unfold stocked,wt,empty_row. rewrite visible_row.
   change (B0of P (dM f)<=Z.of_N (a-2))%Z.
   apply large_B0;[exact HR|exact (max_width f HD)|].
   pose proof (lin3e274_return.next_scale P).
   pose proof (compare_p4 (S (Pnx P)) (pk+S (Pnx P)) ltac:(lia)).
   pose proof (four_pos P). rewrite N_nat_Z in Y. nia. }
 pose proof (hold_row f r 2 _ wt ltac:(lia) Pr O Hs) as P3.
 rewrite N2Nat.id.
 split;[exact P3|]. split;[|reflexivity].
 apply (row_clock _ _ _ _ _ P3). eexists. unfold wt,empty_row. rewrite visible_row. reflexivity.
Qed.
End Merged.
