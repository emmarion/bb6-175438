(* lin3xu0_fast (stage lin3xu0, ROWGEN): a fast copy of lin3xu0_reg.genLevelT, EQUAL to it for all arguments (genQ_ok): paid and tie rows by the logarithmic tests of lin3xt5_tab (a yes proves the old test, a no falls back), the rest with the products and powers of lin3xg8_pow.  No law. *)
From L3 Require lin3xt5_tab lin3xt5_base lin3xu0_kind lin3xe6_ap lin3xe2_num lin3xe2_reg lin3xg8_reg lin3xg8_high lin3xs4_fast lin3xs4_reg lin3xh0_fastgen lin3xh1_reg lin3xt0_num lin3w54_wfast lin3xe2_test lin3xu0_cap lin3xu0_arr lin3xu0_arrive lin3xu0_state lin3xu0_reg.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e221_loop lin3w48_pow lin3w48_fast lin3xg8_pow lin3y03_num.
From L3 Require Import lin3xe2_num lin3xs4_reg lin3xu0_state lin3xu0_kind lin3xu0_reg.
Local Open Scope Z_scope.
Local Notation safeQ := lin3xg8_reg.q_w48_fast_safeE.
Local Notation zeroQ := lin3xg8_reg.q_w48_fast_zeroE.
Local Notation over3Q := lin3xg8_reg.q_w48_fast_over3E.
Local Notation tollQ := lin3xg8_reg.q_w48_fast_tollE.
Local Notation cutQ := lin3xg8_reg.q_w48_fast_cutE.
Local Notation gUQ := lin3xg8_reg.q_w48_fast_gUe.
Local Notation tabQ := lin3xg8_reg.q_w48_fast_table.
Local Notation getQ := lin3xg8_reg.q_w48_fast_getE.
Definition cap5Q (e:ent) (U I X:Z) : bool := (0<=?X) &&& leZ (mulUq (2,0) (mulUq (gUQ e U I) (eKU e))) (mulDq (11,0) (eTD e)).
Definition cap4Q (e:ent) (U I X:Z) : bool := (0<=?X) &&& leZ (mulUq (2,0) (mulUq (gUQ e U I) (eKU e))) (mulDq (8,0) (eTD e)).
Lemma cap5Q_ok e U I X : cap5Q e U I X=cap5E e U I X. Proof. unfold cap5Q,cap5E. rewrite lin3xg8_reg.q_w48_fast_gUe_ok,!mulUq_ok,mulDq_ok. reflexivity. Qed.
Lemma cap4Q_ok e U I X : cap4Q e U I X=lin3xu0_cap.cap4E e U I X. Proof. unfold cap4Q,lin3xu0_cap.cap4E. rewrite lin3xg8_reg.q_w48_fast_gUe_ok,!mulUq_ok,mulDq_ok. reflexivity. Qed.
Definition carryQ k (e:ent) (U M X:Z) : bool :=
 safeQ e (U-1) X &&& over3Q e U (U/2) X &&& cap5Q e U (U/2) X &&& zeroQ e (M-1) X &&& (U mod 4=?0)%Z &&& (U+2<=?M)%Z &&& lin3w48_c_w12_level.bigT k U.
Definition tallQ k (e:ent) (U M X:Z) : bool := lin3w48_c_w12_level.bigT k U &&& (safeQ e (U-1) X &&& tollQ e U (U/2) X &&& zeroQ e (M-1) X &&& (9<=?U)%Z &&& (U<?M)%Z).
Definition underAQ (e:ent) (U I X:Z) : bool := if 0<=?X then leZ (mulUq (61440,0) (mulUq (gUQ e U I) (eKU e))) (mulDq (491400,0) (eTD e)) else false.
Lemma underAQ_ok e U I X : underAQ e U I X=lin3xe6_ap.underAE e U I X. Proof. unfold underAQ,lin3xe6_ap.underAE. rewrite lin3xg8_reg.q_w48_fast_gUe_ok,!mulUq_ok,mulDq_ok. reflexivity. Qed.
Local Notation highQ := lin3xg8_reg.q_w48_fast_highE.
Definition oddWQ k (e:ent) (U M X:Z) : bool := (U mod 2=?1)%Z &&& (U+2<=?M)%Z &&& lin3w48_c_w12_level.bigT k U &&& safeQ e (U-1) X &&& over3Q e U (U/2) X &&& (if underAQ e U (U/2) X then true else lin3xg8_reg.q_w48_fast_underE e U (U/2) X)
 &&& highQ e (U+1) ((U+1)/2) X &&& highQ e (U+1) ((U+1)/2-2) X &&& zeroQ e (M-1) X.
Definition testQ k (e:ent) (U M X:Z) (st:rstate) : bool := match st with
 | Paid => lin3w48_c_w12_level.bigT k U &&& cutQ e U M X
 | Tall => tallQ k e U M X
 | Tie => (9<=?U)%Z &&& (U=?M)%Z &&& safeQ e (U-1) X
 | Odd => if lin3xg8_high.q_xe2_test_oddRowS k e U M X then true else oddWQ k e U M X
 | Spent => lin3xg8_reg.q_w54_wfast_evenRowE k e U M X
 | Carry => carryQ k e U M X end.
Definition raiseQ (b:bool) (e:ent) (M X:Z) (st:rstate) : bool := if b then match st with Paid => true | Tie => false | _ => zeroQ e M X end else true.
Lemma testQ_ok k e U M X st : testQ k e U M X st=testS k e U M X st.
Proof.
 destruct st;cbn [testQ testS].
 - rewrite lin3xg8_reg.q_w48_fast_cutE_ok. reflexivity.
 - unfold tallQ,lin3xt0_num.tallT,lin3xt0_num.tallE. rewrite lin3xg8_reg.q_w48_fast_safeE_ok,lin3xg8_reg.q_w48_fast_tollE_ok,lin3xg8_reg.q_w48_fast_zeroE_ok. reflexivity.
 - rewrite lin3xg8_reg.q_w48_fast_safeE_ok. reflexivity.
 - rewrite lin3xg8_high.q_xe2_test_oddRowS_ok. unfold oddWQ,oddW. rewrite lin3xg8_reg.q_w48_fast_safeE_ok,lin3xg8_reg.q_w48_fast_over3E_ok,underAQ_ok,lin3xg8_reg.q_w48_fast_underE_ok,!lin3xg8_reg.q_w48_fast_highE_ok,lin3xg8_reg.q_w48_fast_zeroE_ok. reflexivity.
 - apply lin3xg8_reg.q_w54_wfast_evenRowE_ok.
 - unfold carryQ,carryT. rewrite lin3xg8_reg.q_w48_fast_safeE_ok,lin3xg8_reg.q_w48_fast_over3E_ok,cap5Q_ok,lin3xg8_reg.q_w48_fast_zeroE_ok. reflexivity.
Qed.
Lemma raiseQ_ok b e M X st : raiseQ b e M X st=raiseT b e M X st.
Proof. unfold raiseQ,raiseT. rewrite lin3xg8_reg.q_w48_fast_zeroE_ok. reflexivity. Qed.
Definition rowKQ k (e:ent) (X:Z) (b:bool) (U M:Z) (kd:rkind) : bool := match kd with
 | Norm => if U<?M then (9<=?U) &&& lin3w48_c_w12_level.bigT k U &&& safeQ e (U-1) X &&& zeroQ e (M-1) X &&& (if highQ e U (U/2) X &&& highQ e U (U/2-2) X then true else tollQ e U (U/2) X &&& (if b then zeroQ e M X else true))
           else raiseQ b e M X Tie &&& testQ k e U M X Tie
 | _ => raiseQ b e M X (kind0 U M kd) &&& testQ k e U M X (kind0 U M kd) end.
Lemma rowKQ_ok k e X b U M kd : rowKQ k e X b U M kd=rowK k e X b U M kd.
Proof.
 destruct kd;cbn [rowKQ rowK];unfold rowS;rewrite raiseQ_ok,testQ_ok;[|reflexivity|reflexivity].
 rewrite lin3xg8_reg.q_w48_fast_safeE_ok,!lin3xg8_reg.q_w48_fast_zeroE_ok,!lin3xg8_reg.q_w48_fast_highE_ok,lin3xg8_reg.q_w48_fast_tollE_ok. reflexivity.
Qed.
(* a paid or tie row in logarithms *)
Local Notation ltabN := (lin3xt5_tab.ltab lin3xt5_base.pp lin3xt5_base.a1v lin3xt5_base.m1v lin3xt5_base.b1v lin3xt5_base.n1v lin3xt5_base.m2v lin3xt5_base.n2v).
Definition logT (k:nat) (lt:list lin3xt5_row.lent) (j:nat) (b:bool) (U M:Z) (kd:rkind) : bool := match kd,b with Norm,false => lin3xt5_tab.at_ lt j (lin3xt5_tab.rowQ lin3xt5_base.pp k U M) | _,_ => false end.
Lemma logT_ok k X n j b U M kd : lin3xt5_tab.okL k X=true -> logT k (ltabN k X n) j b U M kd=true -> rowK k (direct k X j) X b U M kd=true.
Proof.
 intros O H. destruct kd;try discriminate H. destruct b;[discriminate H|]. cbn [logT] in H.
 assert (H':lin3xt5_tab.at_ (ltabN k X n) j (lin3xt5_tab.rowL lin3xt5_base.pp k U M)=true).
 { revert H. unfold lin3xt5_tab.at_. destruct (nth_error _ j);[apply lin3xt5_tab.rowQ_ok|discriminate]. }
 pose proof (lin3xt5_tab.row_l lin3xt5_base.pp lin3xt5_base.pp_low lin3xt5_base.pp_high _ _ _ _ _ _ lin3xt5_base.A1 lin3xt5_base.M1 lin3xt5_base.B1 lin3xt5_base.N1 lin3xt5_base.M2 lin3xt5_base.N2 lin3xt5_base.S1 lin3xt5_base.S2 lin3xt5_base.S3 k X O n j U M H') as R.
 cbn [rowK]. apply both in R. destruct R as (N9 & R). destruct (U<?M) eqn:J.
 - apply both in R. destruct R as (B & C). unfold cutE in C. do 5 (apply both in C;let A:=fresh "A" in destruct C as (C & A)). rewrite N9,B,A2,A,A1,A0. reflexivity.
 - apply both in R. destruct R as (Eq & S0). unfold rowS,raiseT. cbn [testS]. rewrite N9,Eq,S0. reflexivity.
Qed.
Fixpoint rowsKQ k (X:Z) (ok:bool) (lt:list lin3xt5_row.lent) (tb:nat->ent) (j:nat) (b:bool) (M:Z) (us:list (Z*rkind)) : bool := match us with
 | nil => true | (U,kd)::us' => (if ok &&& logT k lt j b U M kd then true else rowKQ k (tb j) X b U M kd) &&& rowsKQ k X ok lt tb (S j) (isCarry (kind0 U M kd)) ((U-9)/4) us' end.
Lemma rowsKQ_ok k X n tb tb' (H:forall j,tb j=direct k X j) (H':forall j,tb' j=direct k X j) us : forall j b M,rowsKQ k X (lin3xt5_tab.okL k X) (ltabN k X n) tb j b M us=rowsK k X tb' j b M us.
Proof.
 induction us as [|[U kd] us IH];intros j b M;[reflexivity|]. cbn [rowsKQ rowsK]. rewrite IH,rowKQ_ok,H,H'. f_equal.
 destruct (lin3xt5_tab.okL k X &&& logT k (ltabN k X n) j b U M kd) eqn:E;[|reflexivity].
 apply both in E. destruct E as (O & L). rewrite (logT_ok _ _ _ _ _ _ _ _ O L). reflexivity.
Qed.
Definition arrQ (X:Z) (e3:ent) (rows:list (Z*rstate)) : bool := match rows with
 | (_,s2)::(U3,s3)::us => List.forallb (fun p=>lin3xu0_arrive.quiet (snd p)) us &&&
   match s2,s3 with
   | Tie,_ => false | Carry,_ => lin3xu0_arr.okPaid s3
   | _,Carry => cap4Q e3 U3 (U3/2)%Z X &&& match us with (_,s4)::_ => lin3xu0_arr.okPaid s4 | nil => false end
   | _,_ => true end
 | _ => false end.
Lemma arrQ_ok X e rows : arrQ X e rows=lin3xu0_arr.arrT X e rows.
Proof. unfold arrQ,lin3xu0_arr.arrT. destruct rows as [|[U2 s2] [|[U3 s3] us]];[reflexivity|reflexivity|]. rewrite cap4Q_ok. reflexivity. Qed.
Definition genRowsQ (k z:nat) (X F:Z) (b:bool) (p:rstate->bool) (rows:list (Z*rkind)) : bool :=
 let us:=lin3xe2_reg.fill (3+z) (F+1)%Z rows in let tb:=tabQ k X 3 in let vs:=statesK (F+1)%Z us in
 headIs p vs &&& rowsKQ k X (lin3xt5_tab.okL k X) (ltabN k X (3+z)) (getQ k X tb) 0 b (F+1)%Z us &&& arrQ X (getQ k X tb 1) vs &&& lin3w48_c_w12_level.isF1 (List.last (rowsFr lin3f27_link.FE vs) lin3f27_link.FE).
Lemma genRowsQ_ok k z X F b p rows : genRowsQ k z X F b p rows=genRows k z X F b p rows.
Proof.
 unfold genRowsQ,genRows. cbv zeta. rewrite arrQ_ok,!lin3xg8_reg.q_w48_fast_table_ok.
 assert (G:forall j,getQ k X (table k X 3) j=direct k X j) by (intro j;rewrite lin3xg8_reg.q_w48_fast_getE_ok;apply get_eq).
 rewrite (rowsKQ_ok k X (3+z) _ (getE k X (table k X (3+z))) G (get_eq k X (3+z))),G,get_eq. reflexivity.
Qed.
Local Notation rootQ := lin3xg8_reg.q_y03_num_rootT.
Definition partsQ (k z:nat) (one:bool) (t:ProdLevel) : bool := let X:=scaleT k in let C:=pC t in let F:=((C-12)/4)%Z in
 if lin3xs4_reg.plainR (pR t) then rootQ k (pR t) C &&& genRowsQ k z X F false anyS (rowsAll t) else
 if (C mod 4=?1)%Z then genRowsQ k z X F false noCarry (rowsAll t) &&&
   (if rootQ k (pR t) C then (match pR t with Low | High => true | _ => false end) else one &&& (match pR t with High => true | _ => false end) &&& lin3xh0_fastgen.q_xh1_reg_rootW k C)
 else (C mod 4=?3)%Z &&& (match pR t with Low | Mid | High => true | _ => false end) &&& rootQ k (pR t) C &&& genRowsQ k z X F true lin3xu0_arr.okPaid (rowsAll t).
Definition genQ (n0 z:nat) (t:ProdLevel) : bool := let k:=level (S n0) in numG k z t &&&
 let one:=lin3xs4_fast.q_xs4_reg_oneStop n0 (pS t) (pQ t) in (if one then true else lin3xs4_fast.q_xs4_reg_twoStop n0 (pS t) (pQ t)) &&& partsQ k z one t.
Theorem genQ_ok n0 z t : genQ n0 z t=genLevelT n0 z t.
Proof.
 unfold genQ,genLevelT,partsQ,genParts. cbv zeta. rewrite lin3xs4_fast.q_xs4_reg_oneStop_ok,lin3xs4_fast.q_xs4_reg_twoStop_ok,lin3xg8_reg.q_y03_num_rootT_ok,lin3xh0_fastgen.q_xh1_reg_rootW_ok,!genRowsQ_ok. reflexivity.
Qed.
