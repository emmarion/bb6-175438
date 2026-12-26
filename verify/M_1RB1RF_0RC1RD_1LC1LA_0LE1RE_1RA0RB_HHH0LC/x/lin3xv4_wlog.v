(* lin3xv4_wlog (stage lin3xv4): the ratio tests of a leaning row in LOGARITHMS at the width of the base (tests in the form of lin3ya2_wrow / lin3ya2_wtest), and leanV: a fast copy of lin3xv4_reg.leanLevelT, EQUAL to it for all arguments (leanV_ok).
   Rows: logarithms first, the products of lin3xv4_fast only for a row the logarithms do not show.  No law. *)
From Coq Require Import Arith Lia List ZArith NArith Bool.
From L3 Require lin3w08_pow lin3ya0_eq0 lin3xt5_base lin3ya0_width lin3w48_fast lin3ya0_z_w48_fast lin3w48_c_w12_level lin3xs4_fast lin3xg8_reg lin3xu8_arr lin3xv4_num lin3xv4_state lin3xv4_reg lin3xv4_fast.
From L3 Require Import lin3w48_pow lin3w48_c_w11_tests lin3w48_fast lin3y03_num lin3xe2_num lin3xs4_reg lin3xt5_log lin3xt5_row lin3ya0_z_w48_pow lin3ya0_z_w48_c_w11_tests lin3ya0_z_w48_fast lin3ya2_wlog lin3ya2_wrow lin3ya2_wbase lin3ya2_wtest.
From L3 Require lin3xu0_state lin3e221_loop lin3xu0_state lin3xu0_kind lin3xu0_reg.
Import ListNotations.
Local Open Scope Z_scope.
Definition c8a : Z := Eval vm_compute in cU (2^20*8+1,0).
Definition c8b : Z := Eval vm_compute in cD (2^20*1,0).
Definition c867a : Z := Eval vm_compute in cU (2^20*867+100,0).
Definition c867b : Z := Eval vm_compute in cD (2^20*100,0).
Definition c1066a : Z := Eval vm_compute in cU (100,0).
Definition c1066b : Z := Eval vm_compute in cD (1066,0).
(* AN UNCUT ROW (its date is the bound the row below leaves): only `safe`, at the 1024 bits of the old walk, by the logarithms of lin3ya2 at width 1024. *)
Local Notation w0 := lin3ya0_width.w1024.
Definition l_tie k (X:Z) (lt0:list lent) (j:nat) (b:bool) (U M:Z) (kd:rkind) : bool := match kd,b with Norm,false => (9<=?U) &&& (U=?M) &&& @l_safeE w0 (getL k X lt0 j) (U-1) X | _,_ => false end.
Lemma safe_old k X j H : @safeE w0 (@direct w0 k X j) H X=lin3w48_fast.safeE (lin3w48_fast.direct k X j) H X.
Proof. rewrite lin3ya0_eq0.s_w48_fast_safeE,lin3ya0_eq0.s_w48_fast_direct. reflexivity. Qed.
Lemma l_tie_ok k X n j b U M kd : l_tie k X (@tabV w0 k X n) j b U M kd=true -> lin3xu0_kind.rowK k (lin3w48_fast.direct k X j) X b U M kd=true.
Proof.
 intro H. destruct kd;try discriminate H. destruct b;[discriminate H|]. cbn [l_tie] in H. destruct (9<=?U) eqn:N9;[|discriminate H]. destruct (U=?M) eqn:Eq;[|discriminate H].
 pose proof (@m_safeE w0 _ _ (U-1) X (@rel_nth w0 k X n j) H) as S0. rewrite safe_old in S0.
 cbn [lin3xu0_kind.rowK]. rewrite (proj2 (Z.ltb_ge _ _)) by (apply Z.eqb_eq in Eq;lia). unfold lin3xu0_state.rowS,lin3xu0_state.raiseT. cbn [lin3xu0_state.testS]. rewrite N9,Eq,S0. reflexivity.
Qed.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Section Prec.
Variable p : Z.
Hypothesis p_low : 140<=p.
Hypothesis p_high : p+2<=baseW.
Local Notation P := (2^p).
Local Notation Q := (2^(p-20)).
Definition geL (ca cb:Z) (l:lent) (U I:Z) : bool := inU U I &&& (ca*Q+lTU l+1<=?cb*Q+(gDL p l U I+lKL l-1)-1).
Definition leL (cb ca:Z) (l:lent) (U I:Z) : bool := inU U I &&& (cb*Q+(gUL p l U I+lKU l+1)+1<=?ca*Q+lTD l-1).
Variables (e:ent) (l:lent) (X:Z).
Hypothesis G : good p e l.
Hypothesis X0 : 0<=X.
Lemma ge_l a b ca cb U I : 1<=a -> 1<=b -> ca=cU (2^20*a+b,0) -> cb=cD (2^20*b,0) -> geL ca cb l U I=true -> lin3xv4_num.geE e U I X a b=true.
Proof.
 intros A1 B1 Ea Eb H. unfold geL in H. destruct (inU U I) eqn:A;[|discriminate H]. apply Z.leb_le in H. unfold lin3xv4_num.geE. rewrite (proj2 (Z.leb_le _ _) X0). pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum p p_low p_high _ _ _ _ _ _ _ _ _ TU _ (dn_mul p ltac:(lia) p_high _ _ _ _ (dn_g p p_low p_high _ _ G _ _ A) KL) H).
 - apply up_small;[exact p_low|split;cbn [fst snd];lia|exact Ea].
 - apply dn_small;[exact p_low|split;cbn [fst snd];lia|exact Eb].
Qed.
Lemma le_l a b ca cb U I : 1<=a -> 1<=b -> cb=cU (b,0) -> ca=cD (a,0) -> leL cb ca l U I=true -> lin3xv4_num.leE e U I X a b=true.
Proof.
 intros A1 B1 Eb Ea H. unfold leL in H. destruct (inU U I) eqn:A;[|discriminate H]. apply Z.leb_le in H. unfold lin3xv4_num.leE. rewrite (proj2 (Z.leb_le _ _) X0). pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum p p_low p_high _ _ _ _ _ _ _ _ _ (up_mul p ltac:(lia) p_high _ _ _ _ (up_g p p_low p_high _ _ G _ _ A) KU) _ TD H).
 - apply up_small;[exact p_low|split;cbn [fst snd];lia|exact Eb].
 - apply dn_small;[exact p_low|split;cbn [fst snd];lia|exact Ea].
Qed.
End Prec.
Definition l_leanT k (o:le) (U M X:Z) : bool := lin3w48_c_w12_level.bigT k U &&& (U+2<=?M) &&& l_safeE o (U-1) X &&& ((0<=?X) &&& onL o (fun l=>geL pw c8a c8b l U (U/2))) &&& ((0<=?X) &&& onL o (fun l=>leL pw c1066a c1066b l U (U/2))) &&&
 (if Z.even U then (0<=?X) &&& onL o (fun l=>geL pw c867a c867b l U (U/2)) else true) &&& l_zeroE o (M-1) X.
Lemma m_ge a b ca cb o e U I X : 1<=a -> 1<=b -> ca=cU (2^20*a+b,0) -> cb=cD (2^20*b,0) -> rel o e -> (0<=?X) &&& onL o (fun l=>geL pw ca cb l U I)=true -> lin3xv4_num.geE e U I X a b=true.
Proof.
 intros A1 B1 Ea Eb (R & W) H. destruct (0<=?X) eqn:Xx;[|discriminate H]. apply Z.leb_le in Xx. destruct o as [l|];[|discriminate H]. destruct W as [W|(W1 & W2)];[discriminate W|].
 exact (ge_l pw W1 W2 e l X R Xx a b ca cb U I A1 B1 Ea Eb H).
Qed.
Lemma m_le a b ca cb o e U I X : 1<=a -> 1<=b -> cb=cU (b,0) -> ca=cD (a,0) -> rel o e -> (0<=?X) &&& onL o (fun l=>leL pw cb ca l U I)=true -> lin3xv4_num.leE e U I X a b=true.
Proof.
 intros A1 B1 Eb Ea (R & W) H. destruct (0<=?X) eqn:Xx;[|discriminate H]. apply Z.leb_le in Xx. destruct o as [l|];[|discriminate H]. destruct W as [W|(W1 & W2)];[discriminate W|].
 exact (le_l pw W1 W2 e l X R Xx a b ca cb U I A1 B1 Eb Ea H).
Qed.
Lemma m_leanT k o e U M X : rel o e -> l_leanT k o U M X=true -> lin3xv4_state.leanT k e U M X=true.
Proof.
 intro R. unfold l_leanT,lin3xv4_state.leanT. generalize (m_safeE o e (U-1) X R) (m_zeroE o e (M-1) X R). generalize (l_safeE o (U-1) X) (safeE e (U-1) X) (l_zeroE o (M-1) X) (zeroE e (M-1) X). intros s s' y y' Hs Hy.
 assert (G8:(0<=?X) &&& onL o (fun l=>geL pw c8a c8b l U (U/2))=true -> lin3xv4_num.geE e U (U/2) X 8 1=true) by (apply m_ge;[lia|lia|vm_compute;reflexivity|vm_compute;reflexivity|exact R]).
 assert (GL:(0<=?X) &&& onL o (fun l=>leL pw c1066a c1066b l U (U/2))=true -> lin3xv4_num.leE e U (U/2) X 1066 100=true) by (apply m_le;[lia|lia|vm_compute;reflexivity|vm_compute;reflexivity|exact R]).
 assert (G9:(0<=?X) &&& onL o (fun l=>geL pw c867a c867b l U (U/2))=true -> lin3xv4_num.geE e U (U/2) X 867 100=true) by (apply m_ge;[lia|lia|vm_compute;reflexivity|vm_compute;reflexivity|exact R]).
 revert G8 GL G9. generalize ((0<=?X) &&& onL o (fun l=>geL pw c8a c8b l U (U/2))) ((0<=?X) &&& onL o (fun l=>leL pw c1066a c1066b l U (U/2))) ((0<=?X) &&& onL o (fun l=>geL pw c867a c867b l U (U/2))).
 intros a b c Ha Hb Hc H. destruct (lin3w48_c_w12_level.bigT k U);[|discriminate H]. destruct (U+2<=?M);[|discriminate H].
 destruct s;[|discriminate H]. destruct a;[|discriminate H]. destruct b;[|discriminate H]. rewrite (Hs eq_refl),(Ha eq_refl),(Hb eq_refl).
 destruct (Z.even U);[destruct c;[|discriminate H];rewrite (Hc eq_refl)|];exact (Hy H).
Qed.
Definition l_paid k (o:le) (U M X:Z) (st:lin3xu0_state.rstate) : bool := match st with lin3xu0_state.Paid => lin3w48_c_w12_level.bigT k U &&& l_cutE o U M X | _ => false end.
Lemma m_paid k o e U M X st : rel o e -> l_paid k o U M X st=true -> lin3xv4_state.paidW k e U M X st=true.
Proof. intro R. destruct st;try discriminate. cbn [l_paid lin3xv4_state.paidW]. apply and_m;[exact (fun h=>h)|]. apply m_cutE. exact R. Qed.
Local Notation oldE k X := (lin3xg8_reg.q_w48_fast_direct k X).
Local Notation newE k X := (lin3ya0_z_xg8_reg.q_w48_fast_direct k X).
Fixpoint rowsV k (X:Z) (lt lt0:list lent) (j:nat) (b:bool) (M:Z) (us:list (Z*rkind)) : bool := match us with
 | nil => true | (U,kd)::us' => (if l_paid k (getL k X lt j) U M X (lin3xu0_kind.kind0 U M kd) then true else if l_tie k X lt0 j b U M kd then true else if lin3xv4_fast.paidQ k (newE k X j) U M X (lin3xu0_kind.kind0 U M kd) then true else lin3xu0_fast.rowKQ k (oldE k X j) X b U M kd)
   &&& rowsV k X lt lt0 (S j) (lin3xu0_state.isCarry (lin3xu0_kind.kind0 U M kd)) ((U-9)/4) us' end.
Lemma rowsV_ok k X n tb tw (H:forall j,tb j=lin3w48_fast.direct k X j) (H':forall j,tw j=direct k X j) us : forall j b M,rowsV k X (tabV k X n) (@tabV w0 k X n) j b M us=lin3xv4_state.rowsKW k X tb tw j b M us.
Proof.
 induction us as [|[U kd] us IH];intros j b M;[reflexivity|]. cbn [rowsV lin3xv4_state.rowsKW]. unfold lin3xv4_state.rowKW.
 rewrite IH,lin3xu0_fast.rowKQ_ok,lin3xv4_fast.paidQ_ok,lin3xg8_reg.q_w48_fast_direct_ok,lin3ya0_z_xg8_reg.q_w48_fast_direct_ok,H,H'.
 match goal with |- (if ?a then _ else false)=(if ?c then _ else false) => assert (E:a=c);[|rewrite E;reflexivity] end.
 destruct (l_paid _ _ _ _ _ _) eqn:L;[rewrite (m_paid k _ _ U M X _ (rel_nth k X n j) L);reflexivity|].
 destruct (l_tie _ _ _ _ _ _ _ _) eqn:L2;[rewrite (l_tie_ok _ _ _ _ _ _ _ _ L2);match goal with |- _=(if ?c then _ else _) => destruct c end;reflexivity|reflexivity].
Qed.
Definition leanRowsV (k z:nat) (X F:Z) (rows:list (Z*rkind)) : bool := let us:=lin3xe2_reg.fill (3+z) (F+1)%Z rows in let lt:=tabV k X (3+z) in let lt0:=@tabV w0 k X (3+z) in match us with
 | nil => false
 | (U2,_)::us3 => let vs:=lin3xu0_kind.statesK ((U2-9)/4)%Z us3 in (if l_leanT k (getL k X lt 0) U2 (F+1)%Z X then true else lin3xv4_fast.leanTQ k (newE k X 0) U2 (F+1)%Z X) &&& rowsV k X lt lt0 1 false ((U2-9)/4)%Z us3 &&&
    lin3xu8_arr.newT ((U2,lin3xu0_state.Paid)::vs) &&& lin3w48_c_w12_level.isF1 (List.last (lin3xu0_state.rowsFr (lin3xv4_state.leanNext U2) vs) (lin3xv4_state.leanNext U2)) end.
Lemma leanRowsV_ok k z X F rows : leanRowsV k z X F rows=lin3xv4_reg.leanRows k z X F rows.
Proof.
 unfold leanRowsV,lin3xv4_reg.leanRows. cbv zeta. destruct (lin3xe2_reg.fill (3+z) (F+1)%Z rows) as [|[U2 kd] us3];[reflexivity|].
 rewrite (rowsV_ok k X (3+z) _ _ (lin3w48_fast.get_eq k X (3+z)) (get_eq k X (3+z))),lin3xv4_fast.leanTQ_ok,lin3ya0_z_xg8_reg.q_w48_fast_direct_ok,get_eq.
 pose proof (lin3xt5_base.keep _ _ (m_leanT k _ _ U2 (F+1) X (rel_nth k X (3+z) 0))) as E. unfold getL. rewrite E. reflexivity.
Qed.
Definition leanV (n0 z:nat) (t:ProdLevel) : bool := let k:=lin3e221_loop.level (S n0) in let X:=scaleT k in let C:=pC t in lin3xu0_reg.numG k z t &&&
 (if lin3xs4_fast.q_xs4_reg_oneStop n0 (pS t) (pQ t) then true else lin3xs4_fast.q_xs4_reg_twoStop n0 (pS t) (pQ t)) &&& plainR (pR t) &&& lin3xg8_reg.q_y03_num_rootT k (pR t) C &&& leanRowsV k z X ((C-12)/4)%Z (lin3xu0_reg.rowsAll t).
Theorem leanV_ok n0 z t : leanV n0 z t=lin3xv4_reg.leanLevelT n0 z t.
Proof. unfold leanV,lin3xv4_reg.leanLevelT. cbv zeta. rewrite lin3xs4_fast.q_xs4_reg_oneStop_ok,lin3xs4_fast.q_xs4_reg_twoStop_ok,lin3xg8_reg.q_y03_num_rootT_ok,leanRowsV_ok. reflexivity. Qed.
End WidthS.
