(* lin3yb7_w_yb1_kindT (stage lin3yb1), written by work/lin3yb1/gen_kindT.py from lin3yb7_w_yb1_kindA (Section Kind) and lin3yb1_date.cut_index: THE ROWS OF THE LINE FROM ROW LAWS, THE ROW ABOVE A CARRYING ROW MAY BE TIED.
   rowFacts, rowGives, rowLaw stay those of lin3yb7_w_yb1_kindA.
   rowLawN      : rowLaw with an exit front nx : bool -> front -> front (true = the row is visited once more, then the entry front);  law_front : every rowLaw is one (nx = fun _ => f).   For b = false only the plain walk is asked, for b = true only the raised one.
   carryT n m i : what a carrying row owes: marker 0 of the row above is saved or gone at its deadline, and IF that row is tied, it pays there  (it is listed: c may lie one above the last untied row).   lin3yb7_w_yb1_kindA.carryOK asked that it is not tied.
   Mx           : every row from c+1 up is tied (lin3yb7_date.cut_above), so a carrying row and the row above it are listed; no size, no low cut.
   kind_rowT    : every row from its law; a tied row above a carrying one by lin3yb7_w_yb1_tied (tied_raise, tied_link).   Main: rows_ofT, bumped_ofT -> lin3xy2_step.rowsGivenM.  No level by itself, no step bound. *)
From L3 Require lin3yb7_ready lin3yb7_date.
From L3 Require lin3yb7_w_yb1_one lin3yb1_kind2 lin3yb1_crows lin3yb1_carry lin3yb7_w_yb1_bare lin3xt3_lcut lin3xt3_lrows lin3xt3_lorbit lin3exv_edge lin3xs6_z_xk4_kind lin3e786_good lin3e774_third lin3h32_line lin3h36_four lin3h30_ladder.

From L3 Require lin3yb1_kind lin3yb1_four lin3yb1_again lin3yb1_rows2 lin3yb1_own lin3yb1_root.
From L3 Require lin3e227_relay lin3e27_geo lin3e38_lvl lin3e40_w4 lin3e227_upper lin3e9_unit lin3e318_three lin3e39_inst lin3e41_fin lin3e41_tow lin3e565_seed lin3e565_tail lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e774_land lin3e774_residue lin3e774_third lin3e786_good lin3e772_index lin3ex6_open lin3ex6u_c_i40_toll lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h17_e546_gate lin3h22_values lin3h32_rows lin3h36_four lin3h68_price lin3i27_grow lin3i31_tower lin3i37_inst lin3i37_row lin3i38_kept lin3i43_cut lin3i43_rows lin3w11_mass lin3w11_rows lin3x12_guard lin3x12_line lin3x17_row lin3x20_guard lin3xg2_orbit lin3xg2_row lin3xg2_rows lin3xk4_rows lin3xs6_z_xk4_kind lin3xs6_z_xg2_kind lin3xs6_z_f10_guard lin3xt3_lcut lin3xt3_lorbit lin3xt3_lrows lin3ya8_z_xt0_lkind lin3ya8_z_xt0_line lin3ya8_z_xt3_lfree lin3ya3_rows lin3xg2_free lin3xv6_kind lin3e304_many lin3e555_order lin3ya7_rest lin3e257_budget lin3h36_four
  lin3yb1_date lin3yb1_rect lin3yb1_zero lin3yb1_paid.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap.
From L3 Require lin3yb7_w_yb1_kindA lin3yb7_w_yb1_tied lin3yb7_w_yb1_rowsT.
Import ListNotations.
Unset Nia Cache.
Unset Lia Cache.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
From L3 Require lin3yb7_w_xy1_ckind lin3xy2_low.
From L3 Require lin3xw4_row lin3xw4b_row lin3xv9_deep lin3xu2_core lin3yb7_w_xy2_win lin3yb7_w_xy2_lean lin3xu0_row lin3xg2_orbit lin3e437_six.
From L3 Require Import lin3b2_rle lin3xy2_tape lin3yb7_w_xy2_rows lin3xy2_step.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation threshold := lin3e304_many.threshold.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lG := lin3yb1_date.lG.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation sl := lin3yb1_date.sl.

Local Notation rowGap := lin3yb1_kind.rowGap.

Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation linkC := lin3yb1_crows.linkC.
Local Notation keepRow := lin3yb1_again.keepRow.
Local Notation rowEnd := lin3ya3_rows.rowEnd.
Local Notation carryEnd := lin3yb1_carry.carryEnd.
Local Notation bareOf := lin3yb1_carry.bareOf.
Local Notation dueOf := lin3xt3_lcut.dueOf.
Local Notation FE := lin3f27_link.FE.
Local Notation lX := lin3yb1_date.lX.
Local Notation row_carry := lin3yb1_kind.row_carry.
From L3 Require lin3yb7_w_yb1_ckind lin3yb7_w_xy1_kind lin3yb7_w_xy1_kind2 lin3yb7_w_xy1_orbit lin3yb7_w_xy1_cone lin3yb7_w_xy1_crows.
Local Notation tallAt := lin3yb7_w_yb1_ckind.tallAt.
Local Notation carry_top := lin3yb7_w_yb1_ckind.carry_top.
Local Notation carry_mid := lin3yb7_w_yb1_ckind.carry_mid.
Local Notation carry_tied := lin3yb7_w_yb1_ckind.carry_tied.
Local Notation carry_tall := lin3yb7_w_yb1_ckind.carry_tall.
Local Notation carryGap := lin3yb7_w_yb1_ckind.carryGap.
Local Notation rowGapC := lin3yb7_w_yb1_ckind.rowGapC.
Local Notation next_mark := lin3yb7_w_yb1_ckind.next_mark.
Local Notation paidN := lin3yb7_w_yb1_ckind.paidN.
Local Notation tieN := lin3yb7_w_yb1_ckind.tieN.
Local Notation carryN := lin3yb7_w_yb1_ckind.carryN.
Local Notation dateN := lin3yb7_w_yb1_ckind.dateN.
Local Notation wordN := lin3yb7_w_yb1_ckind.wordN.
Local Notation frontN := lin3yb7_w_yb1_ckind.frontN.
Local Notation two_names := lin3yb7_w_yb1_ckind.two_names.
Local Notation last_split := lin3yb7_w_yb1_ckind.last_split.
Local Open Scope nat_scope.
Local Notation rowGrow := lin3f27_link.rowGrow.
From L3 Require lin3yb7_w_xy2_kind.
Local Notation FV := lin3f27_link.FV.
Local Notation front := lin3f27_link.front.
Local Notation rear := (option (list run->list run)).
Local Notation rowFacts := lin3yb7_w_yb1_kindA.rowFacts.
Local Notation rowLaw := lin3yb7_w_yb1_kindA.rowLaw.
Local Notation roomR := lin3yb7_w_yb1_kindA.roomR.
Local Notation markR := lin3yb7_w_yb1_kindA.markR.
Local Notation belowA := lin3yb7_w_yb1_kindA.belowA.
Local Notation choose := lin3yb7_w_yb1_kindA.choose.
Local Notation raiseM := lin3yb7_w_yb1_tied.raiseM.
Definition carryT (n m i:nat) : Prop := let ka:=level n in let ds:=dscG ka in
 S i+5<=ka /\ lU ka m i<lM ka m i /\ markR (ds i) (lin3i27_grow.baseT n (lin3e41_fin.d3K ka 80 80 0) ds i) (lM ka m (S i)) /\
 (lU ka m (S i)=lM ka m (S i) -> (tollL (lSz ka (S i))<=lP ka (S i) (lU ka m (S i)))%Z).
(* THE LAW OF A ROW, ITS EXIT FRONT A FUNCTION OF (visited once more?, entry front) *)
Definition rowGivesN (b cy:bool) (d:ldat) (r:Z) (u D h pm t:nat) (v:lin3e257_budget.fields) (o:rear) (nx:bool->front->front) : Prop :=
 endBM cy d r h t pm v o /\ keepM d r t pm o /\ (b=false -> roomR d r t D -> lin3yb7_w_xy2_rows.linkM false d r t D D v o (nx false)) /\
 (b=true -> markR d r D -> roomR d r t (S D) -> lin3yb7_w_xy2_rows.linkM true d r t D (S D) v o (nx true)) /\ u<=t<D /\ (cy=true -> forall fr,nx b fr<>FV).
Definition rowLawN (n m:nat) (b cy:bool) (i:nat) : Prop := forall d W xs pm,rowFacts n m i d W xs pm ->
 exists t v o nx,rowGivesN b cy d (xs 0) (lU (level n) m i) (lM (level n) m i) (thirdLength (lU (level n) m i)) pm t v o nx.
(* every law with one front is such a law *)
Theorem law_front n m b cy i : rowLaw n m b cy i -> rowLawN n m b cy i.
Proof.
 intros H d W xs pm F. destruct (H d W xs pm F) as (t & v & o & f & A & B & C & E & T & G). exists t,v,o,(fun _:bool=>f).
 split;[exact A|]. split;[exact B|]. split;[intros _;exact C|]. split;[exact E|]. split;[exact T|exact G].
Qed.
Section Kind.
Variables (n m c:nat) (cy:nat->bool).
Local Notation ka := (level n).
Local Notation M := (level n-6).
Local Notation U := (lU (level n) m).
Local Notation D := (lM (level n) m).
Local Notation h2x := (lin3yb1_date.h2 (level n) m).
Local Notation q2 := (lin3yb1_date.s2 (level n) m).
Local Notation Hf := (lin3yb1_date.hf (level n) m).
Local Notation qf := (lin3yb1_date.sf (level n) m).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)).
Local Notation Mj := (Mf h2x Hf).
Hypothesis K : 9<=ka<=ka.
Hypothesis Lf : lin3ex6_open.openReady ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Tp : lin3yb1_date.topDatesL ka m.
Hypothesis NT : U 0<m.
Hypothesis CM : c<M.
Hypothesis Ti : rowTies M c Hf qf.
(* THE ROW KINDS *)
Hypothesis Law : forall i,i+5<=ka -> U i<D i -> rowLawN n m (belowA cy i) (cy i) i.
Hypothesis Cy : forall i,i+5<=ka -> cy i=true -> carryT n m i.
Hypothesis Mx : forall j,c<=j<=M -> U (S j)=D (S j).
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let Two := lin3yb7_w_xy1_kind.Two n m c K Lim Tp NT CM.
Let Rect := lin3yb7_w_xy1_kind.Rect n m c K Lf Lim Tp NT CM.
Let two_dt := lin3yb1_kind.two_dt n m K Tp.
Let row_dt := lin3yb1_kind.row_dt n m K Tp.
Let row_mj := lin3yb1_kind.row_mj n m.
Let low := lin3yb1_kind.low n m K Tp.
Let base2 := lin3yb1_kind.base2 n m K Lim.
Let Ch := lin3yb1_kind.Ch n m c K Tp NT CM.
Let EMk := lin3yb1_kind.EM n K.
Let facts_row := lin3yb7_w_yb1_kindA.facts_row n m c K Lf Lim Tp NT CM.
Let facts_two := lin3yb7_w_yb1_kindA.facts_two n m c K Lim Tp NT CM.
Let Dok i : i+5<=ka -> lin3yb7_ready.dateOK ka (S i) (U i).
Proof. intro I. apply lin3yb7_ready.date_top;[exact K7|exact I|]. pose proof Tp as (_ & _ & _ & _ & T & _). rewrite T. apply le_n. Qed.
Let Sl : lin3yb7_ready.rowSlots q2 qf := lin3yb7_ready.line_slots ka m.
Let Lm : ka<=16*m+43.
Proof. pose proof (proj1 (lin3yb1_date.hf_two ka m (proj1 K) Tp)) as A. pose proof (proj1 Ch) as B. unfold dt2,lin3e565_seed.thirdDate in B. clear - A B. lia. Qed.
Definition ccA (j:nat) : bool := Nat.ltb j M && cy (S j).
Lemma cc_is j : j<=M -> ccA j=cy (S j).
Proof.
 intro J. unfold ccA. destruct (Nat.ltb_spec j M) as [L|L];[reflexivity|]. cbn [andb]. destruct (cy (S j)) eqn:C;[exfalso|reflexivity].
 destruct (Cy (S j) ltac:(lia) C) as (H & _). lia.
Qed.
Lemma under_is j : j<=M -> lin3yb7_w_yb1_rowsT.under (cy 0) ccA j=cy j. Proof. intro J. destruct j as [|j];[reflexivity|]. exact (cc_is j ltac:(lia)). Qed.
Lemma carry_over j : c<=j -> ccA j=false.
Proof.
 intro J. unfold ccA. destruct (Nat.ltb_spec j M) as [L|L];[|reflexivity]. cbn [andb]. destruct (cy (S j)) eqn:C;[exfalso|reflexivity].
 destruct (Cy (S j) ltac:(lia) C) as (_ & Lj & _). pose proof (Mx j ltac:(lia)) as X. lia.
Qed.
(* A TIED ROW ABOVE A CARRYING ONE *)
Theorem raised j : j<=M -> cy j=true -> U (S j)=D (S j) -> let d:=ds j in let r:=bT j in let u:=dt Hf qf j in let v:=cutFields d r (Hf j) (qf j) in
 u=Mj j /\ j<=c /\ raiseM d r u (Mj j) v None /\ (roomR d r u (S (Mj j)) -> lin3yb7_w_xy2_rows.linkM true d r u (Mj j) (S (Mj j)) v None (fun _=>lin3x12_guard.cutFront (qf j))).
Proof.
 intros J Cj Tb. cbv zeta. destruct (Cy j ltac:(lia) Cj) as (_ & Lj & Mk & Tp1). pose proof (Tp1 Tb) as Py.
 pose proof (row_dt j J) as Edt. pose proof (row_mj j) as Emj. assert (Eq:dt Hf qf j=Mj j) by (rewrite Edt,Emj;exact Tb).
 assert (Jc:j<=c) by (destruct (le_lt_dec j c) as [H|H];[exact H|exfalso;destruct j as [|j'];[lia|];pose proof (Mx j' ltac:(lia)) as X;lia]).
 split;[exact Eq|]. split;[exact Jc|]. pose proof EMk as EM. pose proof (Rect j J) as R. destruct (lin3xg2_rows.coords n j) as (El & Ek & Ep). destruct (lin3xg2_orbit.facts_row n M K EM j J) as (_ & Ra & Li & Co & Dh).
 rewrite <-Eq. rewrite <-Emj,<-Eq in Mk. rewrite (lin3i27_grow.baseT_low n d2 ds j) in Mk|-*.
 assert (Bg:lin3yb7_ready.dateOK ka (S (S j)) (thirdDate (Hf j)+qf j)) by (change (lin3yb7_ready.dateOK ka (S (S j)) (dt Hf qf j));rewrite Edt;exact (Dok (S j) ltac:(lia))). assert (Q3:qf j<=3) by exact (proj2 Sl j).
 pose proof (lin3yb7_ready.date_age ka (ds j) (S (S j)) (thirdDate (Hf j)+qf j) Dh Bg) as Ag.
 assert (Pr:rowPrice (ds j) (xs j 0) (dt Hf qf j)=lP ka (S j) (U (S j))).
 { rewrite Edt. change (valueAt (ds j) (xs j 0) (U (S j)) (U (S j)/2)=lP ka (S j) (U (S j))).
   exact (lin3yb1_rect.value_is ka (S j) (ds j) (xs j 0) (U (S j)) (U (S j)/2) _ (proj1 R) El Ek (lin3yb7_w_xy1_kind.base_row n m c K Lf Lim Tp NT CM j J) (lin3xg2_rows.row_mass n K j) ltac:(apply Nat.Div0.div_le_upper_bound;lia)). }
 assert (Tl:(tollL (dP (ds j))<=rowPrice (ds j) (xs j 0) (dt Hf qf j))%Z) by (rewrite Pr,Ep;exact Py).
 split.
 - apply (lin3yb7_w_yb1_tied.tied_raise ka (S (S j)) (ds j) (lin3ex6u_y01h_rows.rowW ka j) (xs j) (Hf j) (qf j));first [exact K7|exact R|exact Ra|exact Li|exact Co|exact Q3|exact Ag|exact Tl|exact Bg|exact El|exact Ek|exact Ep|lia].
 - intro Rm. exact (lin3yb7_w_yb1_tied.tied_link ka (S (S j)) (ds j) _ (xs j) (Hf j) (qf j) K7 ltac:(lia) El Ek Ep R Ra Li Co Q3 Ag Bg Tl _ Mk Rm).
Qed.
(* ONE ROW, TIED OR NOT *)
Local Notation kindT := (nat*lin3e257_budget.fields*rear*(front->front))%type.
Definition goodRow (j:nat) (a:kindT) : Prop := let '(t,v,o,f):=a in
 (j<=c -> if ccA j then carryEnd (ds j) (bT j) (Hf j) t (Mj j) v /\ o=None else passM (ds j) (bT j) (Hf j) t (Mj j) v o) /\
 (roomR (ds j) (bT j) t (lin3yb7_w_yb1_rowsT.DD h2x Hf (cy 0) ccA j) -> lin3yb7_w_xy2_rows.linkM (lin3yb7_w_yb1_rowsT.under (cy 0) ccA j) (ds j) (bT j) t (Mj j) (lin3yb7_w_yb1_rowsT.DD h2x Hf (cy 0) ccA j) v o f) /\ dt Hf qf j<=t<=Mj j /\
 (c<j -> (t=dt Hf qf j /\ v=cutFields (ds j) (bT j) (Hf j) (qf j)) /\ o=None) /\
 (lin3yb7_w_yb1_rowsT.under (cy 0) ccA j=true -> raiseM (ds j) (bT j) t (Mj j) v o) /\ (ccA j=true -> forall fr,f fr<>FV).
Theorem kind_rowT j : j<=M -> exists a:kindT,goodRow j a /\ (U (S j)=D (S j) -> snd a=(if cy j then (fun _:front=>lin3x12_guard.cutFront (qf j)) else lin3x20_guard.tieFront3 (qf j))).
Proof.
 intro J. pose proof (row_dt j J) as Edt. pose proof (row_mj j) as Emj. pose proof (lin3yb1_date.date_dead ka m (S j)) as Dd. pose proof (lin3i27_grow.baseT_low n d2 ds j) as E0.
 unfold goodRow,lin3yb7_w_yb1_rowsT.DD. rewrite (under_is j J),(cc_is j J). destruct (Nat.eq_dec (U (S j)) (D (S j))) as [Tb|Nt].
 - assert (Eq:dt Hf qf j=Mj j) by (rewrite Edt,Emj;exact Tb).
   assert (Cs:cy (S j)=false) by (destruct (cy (S j)) eqn:C;[exfalso;destruct (le_lt_dec (S j+5) ka) as [H|H];[destruct (Cy (S j) H C) as (_ & L & _);lia|lia]|reflexivity]).
   destruct (cy j) eqn:Cj.
   { destruct (raised j J Cj Tb) as (_ & Jc & Rs & Lk). exists (dt Hf qf j,cutFields (ds j) (bT j) (Hf j) (qf j),@None (list run->list run),(fun _:front=>lin3x12_guard.cutFront (qf j))). cbn [snd]. split;[|intros _;reflexivity]. rewrite Cs.
     split;[intros _;exact (pass_plain _ _ _ _ _ _ (proj1 (lin3yb7_w_xy1_orbit.kind_tie n M h2x q2 c Hf qf K Sl Rect j J Eq) Jc))|]. split;[exact Lk|]. split;[lia|]. split;[intro H;exfalso;lia|]. split;[intros _;exact Rs|discriminate]. }
   exists (dt Hf qf j,cutFields (ds j) (bT j) (Hf j) (qf j),@None (list run->list run),lin3x20_guard.tieFront3 (qf j)). cbn [snd]. split;[|intros _;reflexivity]. rewrite Cs.
   pose proof (lin3yb7_w_xy1_orbit.kind_tie n M h2x q2 c Hf qf K Sl Rect j J Eq) as (A & B).
   split;[intro Jc;exact (pass_plain _ _ _ _ _ _ (A Jc))|]. split;[|split;[lia|split;[intros _;split;[split;reflexivity|reflexivity]|split;discriminate]]].
   intro Rm. apply link_plain;[|exact Rm]. intros mg fr Mg _ _. destruct (B mg fr (conj Mg (Z.le_refl _))) as [G|G];[left|right;left];exact G.
 - assert (Lt:U (S j)<D (S j)) by lia.
   assert (Jc:j<=c).
   { destruct (le_lt_dec j c) as [H|H];[exact H|exfalso]. destruct j as [|j'];[lia|]. pose proof (proj1 Ti j' ltac:(lia)) as T1. cbn [lin3ex6u_y01h_rows.Mf] in Emj. lia. }
   destruct (Law (S j) ltac:(lia) Lt _ _ _ _ (facts_row j J Lt)) as (t & v & o & nx & A & B & C & E & T & F). change (belowA cy (S j)) with (cy j) in C,E,F. change (xs j 0) with (xs j 0) in *. rewrite <-E0 in A,B,C,E.
   exists (t,v,o,nx (cy j)). cbn [snd]. split;[|intro H;contradiction]. rewrite Emj.
   split;[intros _;unfold endBM in A;destruct (cy (S j));[exact A|exact (end_passM _ _ _ _ _ _ _ A)]|]. split.
   { destruct (cy j) eqn:Cj;[|exact (C eq_refl)]. exact (E eq_refl (proj1 (proj2 (proj2 (Cy j ltac:(lia) Cj))))). }
   split;[rewrite Edt;lia|]. split;[intro;lia|]. split;[intros _;exact (lin3yb7_w_yb1_tied.keep_raise _ _ _ _ _ _ B)|exact F].
Qed.
(* THE TOP THREE ROWS ARE TIED: THE FRONT LEAVES AT F1 *)
Lemma top_calm j : S j=ka-6 \/ S j=ka-5 -> cy j=false.
Proof.
 intro H. destruct (cy j) eqn:C;[exfalso|reflexivity]. pose proof Tp as (E7 & M7 & E6 & M6 & E5 & M5). destruct (Cy j ltac:(lia) C) as (_ & Lj & _).
 destruct H as [H|H];[replace j with (ka-7) in Lj by lia|replace j with (ka-6) in Lj by lia];lia.
Qed.
Lemma front_topT ff f2 : (forall j,j<=M -> U (S j)=D (S j) -> ff j=(if cy j then (fun _:front=>lin3x12_guard.cutFront (qf j)) else lin3x20_guard.tieFront3 (qf j))) -> forall f0:front,lin3xg2_free.lastG ff 0 (S M) (f2 f0:front)=lin3f27_link.F1.
Proof.
 intros Top f0. pose proof Tp as Tp1. destruct Tp1 as (E7 & M7 & E6 & M6 & E5 & M5).
 assert (A:forall j,S j=ka-6 \/ S j=ka-5 -> ff j=lin3x20_guard.tieFront3 (qf j)).
 { intros j H. rewrite (Top j ltac:(lia) ltac:(destruct H as [H|H];rewrite H;lia)),(top_calm j H). reflexivity. }
 pose proof (Top (M-2) ltac:(lia) ltac:(replace (S (M-2)) with (ka-7) by lia;lia)) as A0.
 replace (S M) with ((M-2)+3) by lia. rewrite last_split. cbn [lin3xg2_free.lastG]. replace (0+(M-2)) with (M-2) by lia.
 rewrite A0,(A (S (M-2)) ltac:(lia)),(A (S (S (M-2))) ltac:(lia)).
 assert (Q1:qf (M-2)=1) by (unfold lin3yb1_date.sf;replace (S (M-2)) with (ka-7) by lia;rewrite E7;reflexivity).
 assert (Q2:qf (S (M-2))=2) by (unfold lin3yb1_date.sf;replace (S (S (M-2))) with (ka-6) by lia;rewrite E6;reflexivity).
 assert (Q0:qf (S (S (M-2)))=0) by (unfold lin3yb1_date.sf;replace (S (S (S (M-2)))) with (ka-5) by lia;rewrite E5;reflexivity).
 rewrite Q1,Q2,Q0. generalize (lin3xg2_free.lastG ff 0 (M-2) (f2 f0)). destruct (cy (M-2));intros [| |];reflexivity.
Qed.
Variables CR QE : nat.
Hypothesis Late : CR<S QE.
Hypothesis Gz : lin3xf3_ofree.growthO (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>(Z.of_nat (Mj j)+1)%Z).
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
(* ALL KINDS AT ONCE; b: row two is visited once more by the root *)
Lemma all_kindsT b : rowLawN n m b (cy 0) 0 -> exists u2 v2 o2 f2 uu vv oo ff,
 lin3yb7_w_yb1_rowsT.twoKind n m h2x q2 u2 v2 (cy 0) o2 f2 /\ (b=false -> lin3yb7_w_xy2_rows.linkM false d2 amK u2 (S m) (S m) v2 o2 f2) /\ keepM d2 amK u2 m o2 /\ (b=true -> markR d2 amK (S m) -> lin3yb7_w_xy2_rows.linkM true d2 amK u2 (S m) (S (S m)) v2 o2 f2) /\
 (forall j,j<=M -> lin3yb7_w_yb1_rowsT.rowKind n h2x c Hf qf uu vv (cy 0) ccA oo j (ff j)) /\ forall f0:front,lin3xg2_free.lastG ff 0 (S M) (f2 f0:front)=lin3f27_link.F1.
Proof.
 intro L0. destruct (L0 _ _ _ _ facts_two) as (u2 & v2 & o2 & nx & A & B & C & E & T & F).
 destruct (choose ((0:nat),cutFields d2 amK 0 0,@None (list run->list run),fun f:front=>f) _ M kind_rowT) as (g & G).
 set (uu:=fun j=>fst (fst (fst (g j)))). set (vv:=fun j=>snd (fst (fst (g j)))). set (oo:=fun j=>snd (fst (g j))). set (ff:=fun j=>snd (g j)).
 assert (G1:forall j,j<=M -> goodRow j (uu j,vv j,oo j,ff j)).
 { intros j J. pose proof (proj1 (G j J)) as H. unfold uu,vv,oo,ff. destruct (g j) as (((t & v) & o) & f). exact H. }
 pose proof two_dt as Edt. assert (Ed:D 0=S m) by reflexivity.
 assert (Dt:dt2 h2x q2<=u2<m) by (destruct B as (B1 & _);destruct o2;cbn [fromM] in B1;lia).
 assert (Dr:forall j,j<=M -> dt Hf qf j<=uu j<=Mj j) by (intros j J;exact (proj1 (proj2 (proj2 (G1 j J))))).
 pose proof (fun mm=>lin3yb7_w_xy2_win.win_two n M m h2x q2 Hf qf u2 uu K EMk Dt Dr CR QE Late Gz mm) as W2.
 pose proof (fun j mm=>lin3yb7_w_xy2_win.win_row n M m h2x q2 Hf qf u2 uu K EMk Dt Dr CR QE Late Gz j mm) as W1.
 exists u2. exists v2. exists o2. exists (nx b). exists uu. exists vv. exists oo. exists ff. rewrite Ed in C,E.
 split;[exact (conj A (conj Dt F))|]. split;[intro Eb;rewrite Eb;apply (C Eb);exact (W2 (S m) ltac:(lia))|]. split;[exact B|]. split;[intros Eb Mk;rewrite Eb;exact (E Eb Mk (W2 (S (S m)) ltac:(lia)))|]. split.
 - intros j J. pose proof (G1 j J) as (H1 & H2 & H3). split;[exact H1|]. split;[|exact H3]. apply H2. apply (W1 j _ J). pose proof (Dr j J). unfold lin3yb7_w_yb1_rowsT.DD. destruct (lin3yb7_w_yb1_rowsT.under (cy 0) ccA j);lia.
 - apply front_topT. intros j J. exact (proj2 (G j J)).
Qed.
(* MAIN 1 *)
Theorem rows_ofT : rowsGivenM n m CR QE (fun B B1=>B1=B) (fun _=>True).
Proof.
 destruct (all_kindsT false (Law 0 ltac:(lia) ltac:(pose proof (eq_refl:D 0=S m);lia))) as (u2 & v2 & o2 & f2 & uu & vv & oo & ff & T2 & L2 & _ & _ & Kd & Fr).
 exact (lin3yb7_w_yb1_rowsT.rows_givenM n M m h2x q2 c Hf qf u2 v2 uu vv (cy 0) ccA o2 oo K EMk Lf Lim Room Ch Sl Lm Ti Rect Two f2 ff carry_over T2 Kd CR QE Late Gz Fr (L2 eq_refl)).
Qed.
(* MAIN 2: the root visits row two once more *)
Theorem bumped_ofT : rowLawN n m true (cy 0) 0 -> markR d2 amK (S m) ->
 rowsGivenM n m CR QE (lin3xy2_low.visitedMap (Pnx (upperP ka)) (lin3e570_row.rowIn (lin3e41_fin.d3K ka 0 0 0) amK (S m))) (fun f=>f=FE).
Proof.
 intros L0 Mk. destruct (all_kindsT true L0) as (u2 & v2 & o2 & f2 & uu & vv & oo & ff & T2 & _ & Go & L2 & Kd & Fr).
 exact (lin3yb7_w_yb1_rowsT.rows_bumpedM n M m h2x q2 c Hf qf u2 v2 uu vv (cy 0) ccA o2 oo K EMk Lf Lim Room Ch Sl Lm Ti Rect Two f2 ff carry_over T2 Kd CR QE Late Gz Fr Go (L2 eq_refl Mk)).
Qed.
End Kind.
