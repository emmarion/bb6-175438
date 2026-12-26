From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e227_upper lin3e233_mark lin3e233_train lin3e242_fall lin3e249_guard lin3e261_birth lin3e279_rows lin3e281_clear lin3e306_contact lin3e306_descend lin3e306_gap lin3e34_tr lin3e41_tow lin3e42_fast lin3e520_gaps lin3e521_scale lin3e525_tick lin3e526_scan lin3e532_budget lin3e536_flow lin3e537_cross lin3e560_gap lin3e565_seed lin3e570_lift lin3e570_ready lin3e570_row lin3e572_start lin3e582_path lin3e583_block lin3e583_four lin3e614_seed lin3e619_place lin3e626_direct lin3e626_kind lin3e640_stop lin3e93_sweep lin3ex6u_c_i33_row lin3h12_route lin3h17_e512_turn lin3h17_e546_gate lin3h18_cycle lin3h22_values lin3h30_ladder lin3h52_chain lin3h53_stack lin3h61_kind lin3h62_rows lin3i25_sizes lin3i27_grow lin3i32_tok lin3i33_ten lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e532_budget lin3e93_sweep lin3h12_route lin3e560_gap lin3e582_path lin3e233_mark lin3e233_train lin3e41_tow lin3e281_clear lin3e279_rows.
Import ListNotations.
From L3 Require Import lin3e536_flow lin3e521_scale lin3e306_gap lin3e242_fall lin3e306_contact lin3e520_gaps lin3e226_space lin3e526_scan lin3e42_fast lin3h30_ladder lin3e537_cross lin3e20_zone lin3e223_place lin3e34_tr lin3h17_e512_turn lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e227_upper.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e42_fast.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3e583_four lin3e583_block lin3e570_row lin3e570_lift lin3e570_ready lin3e565_seed.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
From L3 Require Import lin3h53_stack lin3i25_sizes.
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
From L3 Require Import lin3i27_grow lin3e572_start lin3i32_tok.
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
Local Open Scope nat_scope.
Local Notation routePaid := lin3e583_block.routePaid.
Local Opaque lin3h22_values.amountAt.
From L3 Require Import lin3i33_ten.
Section Ten.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation e := (exitSize n).
Local Notation bT := (baseT n d2 dsc).
Local Notation rU := (rowsUp n d2 dsc).
Local Notation lowD := (lin3i27_grow.lowD d2 dsc).
Local Notation lowR := (lin3i27_grow.lowR n d2 dsc).
Definition towerTen (m q:nat) (Wf:Z) (Uf Kf:nat) : Prop :=
 (forall j, j<=S m -> dP (dsc j)=rowP C (S j)) /\
 (forall j, j<=m -> RegA (dP (dsc j)) /\
    (forall t, t<=3*4^(m-j)-3+4^(m-j)*q -> routePaid (dsc j) (bT j) t) /\
    (forall u, u<=3*4^(m-j)-3+4^(m-j)*q -> rowIn (dsc (S j)) (bT (S j)) u=childClock (dsc j) (bT j) u)) /\
 (forall u, u<=3*4^(S m)-3+4^(S m)*q -> rowIn (dsc 0) (bT 0) u=childClock d2 (amK ka) u) /\
 rowRect (dsc (S m)) Wf (childClock (dsc m) (bT m)) Uf Kf /\ 9<=Uf /\ 4<=Kf.
Lemma ten_linked m q Wf Uf Kf : towerTen m q Wf Uf Kf -> forall c i, i+c=S m ->
 linked (rU i c) (dP (dsc (S m))) (rowIn (dsc (S m)) (bT (S m))) 0 q.
Proof.
 intros (EPs & T & _). induction c as [|c IH];intros i E;[exact I|].
 cbn [rowsUp linked]. assert (Ei:m-i=c) by lia. destruct (T i ltac:(lia)) as (RA & Pay & In1). rewrite Ei in Pay,In1.
 pose proof (pow4_pos c) as Pc.
 split;[exact RA|]. split.
 { intros j Hj. apply Pay. rewrite rows_cnt in Hj. exact Hj. }
 split.
 { destruct c as [|c'].
   - cbn [rowsUp botP]. rewrite (EPs (S m) (le_n _)). replace m with i by lia. rewrite (EPs i ltac:(lia)). reflexivity.
   - cbn [rowsUp botP]. rewrite (EPs (S i) ltac:(lia)),(EPs i ltac:(lia)). reflexivity. }
 split;[|exact (IH (S i) ltac:(lia))].
 intros j Hj. rewrite rows_cnt in Hj.
 destruct c as [|c'].
 - cbn [rowsUp botF botU]. replace (S m) with (S i) by lia. change (3*4^0-3+j) with j. change (0+j) with j.
   apply In1. change (4^0) with 1 in *. lia.
 - cbn [rowsUp botF botU]. pose proof (pow4_pos c') as Pc'. rewrite (Nat.pow_succ_r' 4 c') in *.
   replace (thirdDate (3*4^c'-3)+j) with (3*(4*4^c')-3+j) by (unfold thirdDate;lia).
   apply In1. lia.
Qed.
Lemma ten_clock m q Wf Uf Kf : towerTen m q Wf Uf Kf -> forall i, i<=4^(S m)*q ->
 botF (rU 0 (S m)) (rowIn (dsc (S m)) (bT (S m))) (botU (rU 0 (S m)) 0+i)=childClock d2 (amK ka) (3*4^(S m)-3+i).
Proof.
 intros (_ & _ & In0 & _) i Hi. cbn [rowsUp botF botU]. pose proof (pow4_pos m) as Pm.
 rewrite (Nat.pow_succ_r' 4 m) in *.
 replace (thirdDate (3*4^m-3)+i) with (3*(4*4^m)-3+i) by (unfold thirdDate;lia).
 apply In0. lia.
Qed.
Lemma ten_bottom m q Wf Uf Kf : towerTen m q Wf Uf Kf -> dP d2=C ->
 botP (rU 0 (S m)) (dP (dsc (S m)))=Pnx (dP d2).
Proof.
 intros (EPs & _) E2. rewrite E2. cbn [rowsUp botP]. rewrite (EPs 0 ltac:(lia)). reflexivity.
Qed.
Lemma kind_three kd sk pk tt e1 : kindCase kd sk pk tt e1 ->
 ((sk=lin3e626_kind.PlainB /\ pk+2=e1) \/ (sk=lin3e626_kind.DeathTrain /\ pk+2=e1) \/
  (sk=lin3e626_kind.FrozenV /\ pk=e1)) /\ pk<=tt<=e1+1 /\ e1<=pk+2 /\ pk<=e1.
Proof.
 intros [(_ & A & H1 & H2)|[(_ & A & H1 & H2)|(_ & A & H1 & H2)]].
 - split;[left;exact (conj A H1)|lia].
 - split;[right;left;exact (conj A H1)|lia].
 - split;[right;right;exact (conj A H1)|lia].
Qed.
Lemma armed_facts m q Wf Uf Kf (u:Z) kd sk pk tt e1 :
 let f:=dsc (S m) in let g:=rowIn f (bT (S m)) in let P:=dP f in
 towerTen m q Wf Uf Kf -> 2*rowP C (S (S m))+9<=e1 -> e1+5<=rowP C (S (S (S m))) ->
 kindCase kd sk pk tt e1 -> (p4 tt<=3*(u-tollL P) /\ u-tollL P<=96*p4 tt)%Z ->
 RegA P /\ P=rowP C (S (S m)) /\ 22<=e1 /\ e1+5<=Pnx P /\
 seedRoom f u /\ loneAdmission f (g 0) /\ budgeted f (g 1) [] /\
 present f (bT (S m)) 2 (readyPair P (g 0) (g 1) u) /\ scanned f (g 2) [g 1] /\
 exitTok P (g 2) (S (Pnx P)) (readyPair P (g 0) (g 1) u)
   (fun a=>[lvOf P (empty_row f (g 2) (lin3ex6u_c_i33_row.pairRow f (childClock (dsc m) (bT m)) u) a)]).
Proof.
 intros f g P. subst P g f. intros (EPs & Tr & In0 & Rf & HUf & HKf) He1 He2 KC [Lo Hi].
 assert (EC1:dP (dsc (S m))=rowP C (S (S m))) by exact (EPs (S m) (le_n _)).
 change (rowP C (S (S (S m)))) with (Pnx (rowP C (S (S m)))) in He2.
 assert (E8:8<=rowP C (S (S m))) by (change (rowP C (S (S m))) with (Pnx (rowP C (S m)));unfold Pnx;lia).
 rewrite <-EC1 in He1,He2,E8.
 destruct (kind_three _ _ _ _ _ KC) as (_ & Ht & Hp & _).
 pose proof Rf as (_ & HR & _).
 destruct (lin3ex6u_c_i33_row.merged_ready (dsc (S m)) Wf (childClock (dsc m) (bT m)) Uf Kf Rf HUf HKf u tt ltac:(lia)
   ltac:(lia) ltac:(lia) Lo Hi) as (Sd & LA & B1 & _ & Pr & S0 & XT).
 split;[exact HR|]. split;[exact EC1|]. split;[lia|]. split;[exact He2|].
 exact (conj Sd (conj LA (conj B1 (conj Pr (conj S0 XT))))).
Qed.
End Ten.
