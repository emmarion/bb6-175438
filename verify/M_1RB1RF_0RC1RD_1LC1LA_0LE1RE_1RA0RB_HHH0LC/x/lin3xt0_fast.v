(* lin3xt0_fast (stage lin3xt0): a fast copy of lin3xt0_reg.tallLevelT, EQUAL to it for all arguments (tallF_ok): paid and tie rows of the old kind by the logarithmic tests of lin3xt5_tab (a yes proves the old test, a no falls back to it),
   the rest with the products and powers of lin3xg8_pow.  No law; rowTT_log / thirdTT_log / secT_log are per test. *)
From L3 Require lin3xt5_tab lin3xt5_base lin3xt5_row lin3xe2_num lin3xe2_reg lin3xg8_reg lin3xg8_high lin3xs4_fast lin3xs4_reg lin3xt0_num lin3xt0_rows lin3xt0_reg lin3w48_c_w12_level.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e221_loop lin3w48_pow lin3w48_fast lin3xg8_pow lin3y03_num.
From L3 Require Import lin3xe2_num lin3xs4_reg lin3xt0_rows lin3xt0_reg.
Local Open Scope Z_scope.
Local Notation tabQ := lin3xg8_reg.q_w48_fast_table.
Local Notation getQ := lin3xg8_reg.q_w48_fast_getE.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Local Notation ltabN := (lin3xt5_tab.ltab lin3xt5_base.pp lin3xt5_base.a1v lin3xt5_base.m1v lin3xt5_base.b1v lin3xt5_base.n1v lin3xt5_base.m2v lin3xt5_base.n2v).
Definition tallQ k (e:ent) (U M X:Z) : bool := bigT k U &&& (lin3xg8_reg.q_w48_fast_safeE e (U-1) X &&& lin3xg8_reg.q_w48_fast_tollE e U (U/2) X &&& lin3xg8_reg.q_w48_fast_zeroE e (M-1) X &&& (9<=?U)%Z &&& (U<?M)%Z).
Lemma tallQ_ok k e U M X : tallQ k e U M X=lin3xt0_num.tallT k e U M X.
Proof. unfold tallQ,lin3xt0_num.tallT,lin3xt0_num.tallE. rewrite lin3xg8_reg.q_w48_fast_safeE_ok,lin3xg8_reg.q_w48_fast_tollE_ok,lin3xg8_reg.q_w48_fast_zeroE_ok. reflexivity. Qed.
(* row j of the level in logarithms *)
Definition logR (k:nat) (ok:bool) (lt:list lin3xt5_row.lent) (j:nat) (U M:Z) : bool := ok &&& lin3xt5_tab.at_ lt j (lin3xt5_tab.rowQ lin3xt5_base.pp k U M).
Lemma logR_ok k X n j U M : logR k (lin3xt5_tab.okL k X) (ltabN k X n) j U M=true ->
 (9<=?U)=true /\ (if U<?M then bigT k U &&& cutE (direct k X j) U M X else (U=?M) &&& safeE (direct k X j) (U-1) X)=true.
Proof.
 intro H. unfold logR in H. apply both in H. destruct H as (O & H).
 assert (H':lin3xt5_tab.at_ (ltabN k X n) j (lin3xt5_tab.rowL lin3xt5_base.pp k U M)=true).
 { revert H. unfold lin3xt5_tab.at_. destruct (nth_error _ j);[apply lin3xt5_tab.rowQ_ok|discriminate]. }
 exact (both _ _ (lin3xt5_tab.row_l lin3xt5_base.pp lin3xt5_base.pp_low lin3xt5_base.pp_high _ _ _ _ _ _ lin3xt5_base.A1 lin3xt5_base.M1 lin3xt5_base.B1 lin3xt5_base.N1 lin3xt5_base.M2 lin3xt5_base.N2 lin3xt5_base.S1 lin3xt5_base.S2 lin3xt5_base.S3 k X O n j U M H')).
Qed.
Lemma keepB (a b:bool) : (a=true -> b=true) -> (if a then true else b)=b. Proof. destruct a;[intro H;rewrite (H eq_refl)|];reflexivity. Qed.
Section Level.
Variables (k:nat) (X:Z) (n:nat).
Let ok := lin3xt5_tab.okL k X.
Let lt := ltabN k X n.
(* the entries come as a function: the vm evaluates arguments first, and an entry far above the table costs a power ladder *)
Definition rowF (ok:bool) lt (i:nat) (U M:Z) (kd:tkind) (tb:nat->ent) : bool := match kd with
 | Old Norm => if (if U<?M then true else Nat.leb 1 i) &&& logR k ok lt (S (S i)) U M then true else lin3xg8_high.q_xe2_num_rowT k X i U M Norm (tb (S (S i)))
 | Old kd => lin3xg8_high.q_xe2_num_rowT k X i U M kd (tb (S (S i))) | Tall => tallQ k (tb (S (S i))) U M X end.
Theorem rowTT_log i U M kd tb (H:forall j,tb j=direct k X j) : rowF ok lt i U M kd tb=rowTT k X i U M kd (direct k X (S (S i))).
Proof.
 rewrite <-H. destruct kd as [kd|];[|apply tallQ_ok]. destruct kd;cbn [rowF rowTT];rewrite lin3xg8_high.q_xe2_num_rowT_ok;[|reflexivity|reflexivity].
 apply keepB. intro L. apply both in L. destruct L as (I & L). apply logR_ok in L. destruct L as (N9 & L). rewrite <-H in L. cbn [lin3xe2_num.rowT]. rewrite N9.
 destruct (U<?M);[exact L|]. rewrite I. exact L.
Qed.
Definition thirdF (ok:bool) lt (U M:Z) (kd:tkind) (e:ent) : bool := match kd with
 | Old Norm => if (U<?M) &&& logR k ok lt 1 U M then true else lin3xg8_high.q_xe2_num_thirdT k X U M Norm e
 | Old kd => lin3xg8_high.q_xe2_num_thirdT k X U M kd e | Tall => tallQ k e U M X end.
Theorem thirdTT_log U M kd : thirdF ok lt U M kd (direct k X 1)=thirdTT k X U M kd (direct k X 1).
Proof.
 destruct kd as [kd|];[|apply tallQ_ok]. destruct kd;cbn [thirdF thirdTT];rewrite lin3xg8_high.q_xe2_num_thirdT_ok;[|reflexivity|reflexivity].
 apply keepB. intro H. apply both in H. destruct H as (I & H). apply logR_ok in H. destruct H as (N9 & H). rewrite I in H. exact H.
Qed.
Definition secL (ok:bool) lt (F U:Z) (kd:secKind) : bool := match kd with
 | SPaid => if (U<?F+1) &&& logR k ok lt 0 U (F+1) then true else lin3xs4_fast.q_xs4_reg_secT k X F U SPaid
 | _ => lin3xs4_fast.q_xs4_reg_secT k X F U kd end.
Theorem secT_log F U kd : secL ok lt F U kd=secT k X F U kd.
Proof.
 destruct kd;cbn [secL];rewrite lin3xs4_fast.q_xs4_reg_secT_ok;try reflexivity.
 apply keepB. intro H. apply both in H. destruct H as (I & H). apply logR_ok in H. destruct H as (N9 & H). rewrite I in H. exact H.
Qed.
Fixpoint upL (ok:bool) lt (tb:nat->ent) (i:nat) (M:Z) (us:list (Z*tkind)) : bool := match us with
 | nil => true | (U,kd)::us' => rowF ok lt i U M kd tb &&& upL ok lt tb (S i) ((U-9)/4) us' end.
Theorem upTT_log tb tb' (H:forall j,tb j=direct k X j) (H':forall j,tb' j=direct k X j) us : forall i M,upL ok lt tb i M us=upTT k X tb' i M us.
Proof. induction us as [|[U kd] us IH];intros i M;[reflexivity|]. cbn [upL upTT]. rewrite IH,H',(rowTT_log _ _ _ _ _ H). reflexivity. Qed.
End Level.
Definition tailF (k z:nat) (X U2:Z) (f2:lin3f27_link.front) (ok:bool) lt (rows:list (Z*tkind)) : bool := match rows with nil => false | (U3,k3)::us =>
 let M4:=((U3-9)/4)%Z in let vs:=fillT (S z) M4 us in let M3:=((U2-9)/4)%Z in let f3:=nextT f2 U3 M3 k3 in let tb:=tabQ k X 3 in
 (9<=?U2)%Z &&& thirdF k X ok lt U3 M3 k3 (getQ k X tb 1) &&& lin3xe2_reg.endT f3 (upFT f3 M4 vs) &&& upL k X ok lt (getQ k X tb) 0 M4 vs end.
Definition tallF (n0 z:nat) (t:ProdLevel) (rows:list (Z*tkind)) : bool := let k:=level (S n0) in let X:=scaleT k in let F:=((pC t-12)/4)%Z in
 let U2:=fst (pTwo t) in let kd:=snd (pTwo t) in
 numT k z t &&& (if lin3xs4_fast.q_xs4_reg_oneStop n0 (pS t) (pQ t) then true else lin3xs4_fast.q_xs4_reg_twoStop n0 (pS t) (pQ t)) &&&
 plainR (pR t) &&& lin3xg8_reg.q_y03_num_rootT k (pR t) (pC t) &&& notZero kd &&&
 (let ok:=lin3xt5_tab.okL k X in let lt:=ltabN k X (3+z) in secL k X ok lt F U2 kd &&& tailF k z X U2 (secF U2 kd) ok lt rows).
Lemma tailF_ok k z X U2 f2 n rows : tailF k z X U2 f2 (lin3xt5_tab.okL k X) (ltabN k X n) rows=tailTT k z X U2 f2 rows.
Proof.
 unfold tailF,tailTT. destruct rows as [|[U3 k3] us];[reflexivity|]. cbv zeta.
 assert (G:forall j,getQ k X (tabQ k X 3) j=direct k X j) by (intro j;rewrite lin3xg8_reg.q_w48_fast_table_ok,lin3xg8_reg.q_w48_fast_getE_ok;apply get_eq).
 rewrite (upTT_log k X n _ (getE k X (table k X (3+z))) G (get_eq k X (3+z))),G,get_eq,thirdTT_log. reflexivity.
Qed.
Theorem tallF_ok n0 z t rows : tallF n0 z t rows=tallLevelT n0 z t rows.
Proof.
 unfold tallF,tallLevelT. cbv zeta. rewrite lin3xs4_fast.q_xs4_reg_oneStop_ok,lin3xs4_fast.q_xs4_reg_twoStop_ok,lin3xg8_reg.q_y03_num_rootT_ok,tailF_ok,secT_log.
 match goal with |- (if ?a then _ else _) = _ => destruct a;reflexivity end.
Qed.
