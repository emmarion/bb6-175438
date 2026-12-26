(* lin3ya2_wrows, by hand (stage lin3ya2, B2): THE ROW LISTS OF THE REGULAR AND CHILD LEVELS with the logarithm test of lin3ya2_wtest, each EQUAL to the base's own for all arguments and all widths:
   v_T := if l_T then true else q_T, q_T the base's product form (lin3ya0_z_xg8_reg, _xg8_high, lin3ya3_z_xs4_fast).  l_T: text of T; m_T: l_T=true -> T=true; v_T_ok: v_T=T.  Unpaid rows (Tight, Odd2, Low2, Odd3, Even3, the odd floor, a row at a zero second visit) included. *)
From Coq Require Import Arith Lia List ZArith NArith Bool.
From L3 Require lin3w08_pow lin3ya0_width lin3w48_fast lin3ya0_z_w48_fast lin3w48_c_w12_level lin3y01g_cap lin3y01h_cap lin3ya0_z_w54_wfast lin3ya0_z_y03_level lin3ya0_z_xe6_ap lin3ya0_z_xe6_odd lin3ya0_z_xe2_test lin3ya0_z_xe2_num lin3ya0_z_xe2_reg lin3ya3_z_xt3_floorodd lin3ya3_z_xe2_test lin3ya3_z_xe2_num lin3ya3_z_xs4_reg lin3e221_loop lin3xg8_pow lin3ya0_z_xg8_reg lin3ya0_z_xg8_high lin3ya3_z_xs4_fast lin3ya3_z_xu1_fastgen lin3ya0_z_xm2_fastgen lin3ya0_z_xi2_num lin3ya3_z_exv_num.
From L3 Require Import lin3w48_pow lin3w48_c_w11_tests lin3w48_c_w12_level lin3w48_fast lin3y03_num lin3xe2_num lin3xe2_reg lin3xs4_reg lin3xt5_row lin3ya0_z_w48_pow lin3ya0_z_w48_c_w11_tests lin3ya0_z_w48_fast lin3ya2_wrow lin3ya2_wbase lin3ya2_wtest.
Import ListNotations.
Local Open Scope Z_scope.
Lemma keep (a b:bool) : (a=true -> b=true) -> (if a then true else b)=b. Proof. destruct a;intro H;[symmetry;exact (H eq_refl)|reflexivity]. Qed.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Definition l_aboveE k X tb (U4:Z) us (i:nat) : bool :=
 let U:=List.nth i us 0 in let M:=markZ U4 us i in let e:=getL k X tb (S (S (S i))) in
 (9<=?U) &&& (if U<?M then bigT k U &&& l_cutE e U M X else (U=?M) &&& l_safeE e (U-1) X).
Definition l_upF k X tb z U4 us : bool := (Z.of_nat k<=?Z.of_nat k) &&& allE (l_aboveE k X tb U4 us) (List.seq 0 z).
Lemma m_upF k X n n' z U4 us : l_upF k X (tabV k X n) z U4 us=true -> upF k X (table k X n') z U4 us=true.
Proof. unfold l_upF,upF,l_aboveE,aboveE. cbv zeta. mono fail. Qed.
Definition l_oddRowE k (e:le) (U M X:Z) : bool :=
 (U mod 2=?1) &&& (U+2<=?M) &&& (2*(16*Z.of_nat k+80)<=?U) &&& l_safeE e (U-1) X &&& l_over3E e U (U/2) X &&& l_underE e U (U/2) X
  &&& l_highE e (U+1) ((U+1)/2) X &&& l_highE e (U+1) ((U+1)/2-2) X &&& l_zeroE e (M-1) X.
Lemma m_oddRowE k o e U M X : rel o e -> l_oddRowE k o U M X=true -> oddRowE k e U M X=true. Proof. intro R. unfold l_oddRowE,oddRowE. mono fail. Qed.
Definition l_evenRowE k (e:le) (U M X:Z) : bool :=
 l_safeE e (U-1) X &&& l_over3E e U (U/2) X &&& l_underE e U (U/2) X
  &&& l_highE e (U+1) ((U+1)/2) X &&& l_highE e (U+1) ((U+1)/2-2) X &&& l_zeroE e (M-1) X
  &&& (U mod 4=?2) &&& (U+2<=?M) &&& (2*(16*Z.of_nat k+80)<=?U).
Lemma m_evenRowE k o e U M X : rel o e -> l_evenRowE k o U M X=true -> lin3ya0_z_w54_wfast.evenRowE k e U M X=true. Proof. intro R. unfold l_evenRowE,lin3ya0_z_w54_wfast.evenRowE. mono fail. Qed.
Definition l_levelF k z (X F U2 U3 U4:Z) us : bool :=
 let tb:=tabV k X (1+z) in
 bigT k U2 &&& l_cutE (getL k X tb 0) U2 (F+1) X &&& bigT k U3 &&& l_cutE (getL k X tb 1) U3 ((U2-9)/4) X &&& bigT k U4 &&& l_cutE (getL k X tb 2) U4 ((U3-9)/4) X
  &&& l_upF k X tb z U4 us.
Definition l_restF k z (X U2 U3 U4:Z) us : bool :=
 let tb:=tabV k X (1+z) in
 (9<=?U2) &&& bigT k U3 &&& l_cutE (getL k X tb 1) U3 ((U2-9)/4) X &&& bigT k U4 &&& l_cutE (getL k X tb 2) U4 ((U3-9)/4) X &&& l_upF k X tb z U4 us.
Definition l_restUF k z (X U2 U3 U4:Z) us : bool :=
 let tb:=tabV k X (1+z) in
 (9<=?U2) &&& l_oddRowE k (getL k X tb 1) U3 ((U2-9)/4) X &&& bigT k U4 &&& l_cutE (getL k X tb 2) U4 ((U3-9)/4) X &&& l_upF k X tb z U4 us.
Definition l_levelEF k z (X F U2 U3 U4:Z) us : bool :=
 let tb:=tabV k X (1+z) in
 bigT k U2 &&& l_cutE (getL k X tb 0) U2 (F+1) X &&& l_evenRowE k (getL k X tb 1) U3 ((U2-9)/4) X &&& bigT k U4 &&& l_cutE (getL k X tb 2) U4 ((U3-9)/4) X
  &&& l_upF k X tb z U4 us.
Local Ltac rows1 := first [apply m_upF|apply m_oddRowE;rels|apply m_evenRowE;rels].
Lemma m_levelF k z X F U2 U3 U4 us : l_levelF k z X F U2 U3 U4 us=true -> levelF k z X F U2 U3 U4 us=true. Proof. unfold l_levelF,levelF. cbv zeta. mono rows1. Qed.
Lemma m_restF k z X U2 U3 U4 us : l_restF k z X U2 U3 U4 us=true -> restF k z X U2 U3 U4 us=true. Proof. unfold l_restF,restF. cbv zeta. mono rows1. Qed.
Lemma m_restUF k z X U2 U3 U4 us : l_restUF k z X U2 U3 U4 us=true -> restUF k z X U2 U3 U4 us=true. Proof. unfold l_restUF,restUF. cbv zeta. mono rows1. Qed.
Lemma m_levelEF k z X F U2 U3 U4 us : l_levelEF k z X F U2 U3 U4 us=true -> lin3ya0_z_w54_wfast.levelEF k z X F U2 U3 U4 us=true. Proof. unfold l_levelEF,lin3ya0_z_w54_wfast.levelEF. cbv zeta. mono rows1. Qed.
(* ROW TWO, UNPAID *)
Definition l_paidF k (X F U2:Z) : bool := let e:=dirL k X 0 in (9<=?U2)%Z &&& (U2+4<=?F)%Z &&& l_safeE e (U2-1) X &&& l_tollE e U2 (U2/2) X &&& l_zeroE e F X.
Definition l_oddF k (X F U2:Z) : bool := let e:=dirL k X 0 in (U2 mod 2=?1)%Z &&& (U2+1<=?F)%Z &&& (2*(8*Z.of_nat k+64)<=?U2)%Z &&& l_safeE e (U2-1) X &&& l_over3E e U2 (U2/2) X &&& l_underE e U2 (U2/2) X
 &&& l_highE e (U2+1) ((U2+1)/2) X &&& l_highE e (U2+1) ((U2+1)/2-2) X &&& l_zeroE e F X.
Definition l_lowF k (X F U2:Z) : bool := let e:=dirL k X 0 in (U2 mod 4=?2)%Z &&& (U2+4<=?F)%Z &&& (2*(8*Z.of_nat k+64)<=?U2)%Z &&& l_safeE e (U2-1) X &&& l_overE e U2 (U2/2) X &&& l_underE e U2 (U2/2) X
 &&& l_highE e (U2+1) (U2/2) X &&& l_highE e (U2+1) (U2/2-2) X &&& l_zeroE e F X.
Definition l_oddAF k (X F U2:Z) : bool := let e:=dirL k X 0 in
 if (U2 mod 2=?1)%Z then if (U2+1<=?F)%Z then if (2*(8*Z.of_nat k+64)<=?U2)%Z then if l_safeE e (U2-1) X then if l_over3E e U2 (U2/2) X then
 if l_underAE e U2 (U2/2) X then if l_highE e (U2+1) ((U2+1)/2) X then if l_highE e (U2+1) ((U2+1)/2-2) X then l_zeroE e F X
 else false else false else false else false else false else false else false else false.
Definition l_odd20F k (X F U2:Z) : bool := let e:=dirL k X 0 in
 if (U2 mod 2=?1)%Z then if (U2+1<=?F)%Z then if (2*(8*Z.of_nat k+64)<=?U2)%Z then if l_safeE e (U2-1) X then if l_over20E e U2 (U2/2) X then
 if l_underAE e U2 (U2/2) X then if l_highE e (U2+1) ((U2+1)/2) X then if l_highE e (U2+1) ((U2+1)/2-2) X then l_zeroE e F X
 else false else false else false else false else false else false else false else false.
Lemma m_paidF k X F U : l_paidF k X F U=true -> lin3ya0_z_y03_level.paidF k X F U=true. Proof. unfold l_paidF,lin3ya0_z_y03_level.paidF. cbv zeta. mono fail. Qed.
Lemma m_oddF k X F U : l_oddF k X F U=true -> lin3ya0_z_y03_level.oddF k X F U=true. Proof. unfold l_oddF,lin3ya0_z_y03_level.oddF. cbv zeta. mono fail. Qed.
Lemma m_lowF k X F U : l_lowF k X F U=true -> lin3ya0_z_y03_level.lowF k X F U=true. Proof. unfold l_lowF,lin3ya0_z_y03_level.lowF. cbv zeta. mono fail. Qed.
Lemma m_oddAF k X F U : l_oddAF k X F U=true -> lin3ya0_z_xe6_odd.oddAF k X F U=true. Proof. unfold l_oddAF,lin3ya0_z_xe6_odd.oddAF. cbv zeta. mono fail. Qed.
Lemma m_odd20F k X F U : l_odd20F k X F U=true -> lin3ya3_z_xt3_floorodd.odd20F k X F U=true. Proof. unfold l_odd20F,lin3ya3_z_xt3_floorodd.odd20F. cbv zeta. mono fail. Qed.
Definition l_twoT k (X F U:Z) (kd:twoKind) (e:le) : bool := match kd with
 | TwoPaid => bigT k U &&& l_cutE e U (F+1)%Z X | TwoOdd => l_oddF k X F U | TwoEven => l_evenRowE k e U (F+1)%Z X end.
Lemma m_twoT k X F U kd o e : rel o e -> l_twoT k X F U kd o=true -> lin3ya0_z_xe2_reg.twoT k X F U kd e=true.
Proof. intro R. unfold l_twoT,lin3ya0_z_xe2_reg.twoT. destruct kd;mono ltac:(first [apply m_oddF|rows1]). Qed.
(* ROWS FROM THREE UP BY KIND (Norm, OddU, EvenU): the base's lin3ya0_z_xe2_num, and lin3ya3's with the odd floor *)
Definition l_oddRowS k (e:le) (U M X:Z) : bool :=
 (U mod 2=?1) &&& (U+2<=?M) &&& (2*(16*Z.of_nat k+80)<=?U) &&& l_safeE e (U-1) X &&& l_over4E e U (U/2) X &&& l_underE e U (U/2) X
  &&& l_highE e (U+1) ((U+1)/2) X &&& l_highE e (U+1) ((U+1)/2-2) X &&& l_zeroE e (M-1) X.
Definition l_oddRowS3 k (e:le) (U M X:Z) : bool :=
 (U mod 2=?1) &&& (U+2<=?M) &&& (2*(16*Z.of_nat k+80)<=?U) &&& l_safeE e (U-1) X &&& (if l_over4E e U (U/2) X then true else l_over20E e U (U/2) X) &&& l_underE e U (U/2) X
  &&& l_highE e (U+1) ((U+1)/2) X &&& l_highE e (U+1) ((U+1)/2-2) X &&& l_zeroE e (M-1) X.
Lemma m_oddRowS k o e U M X : rel o e -> l_oddRowS k o U M X=true -> lin3ya0_z_xe2_test.oddRowS k e U M X=true. Proof. intro R. unfold l_oddRowS,lin3ya0_z_xe2_test.oddRowS. mono fail. Qed.
Lemma m_oddRowS3 k o e U M X : rel o e -> l_oddRowS3 k o U M X=true -> lin3ya3_z_xe2_test.oddRowS k e U M X=true. Proof. intro R. unfold l_oddRowS3,lin3ya3_z_xe2_test.oddRowS. mono fail. Qed.
Section Kinds.
Variable oddL : nat->le->Z->Z->Z->bool.
Definition l_rowT k X (i:nat) (U M:Z) (kd:rkind) (e:le) : bool := match kd with
 | Norm => (9<=?U)%Z &&& (if (U<?M)%Z then bigT k U &&& l_cutE e U M X else (1<=?i)%nat &&& (U=?M)%Z &&& l_safeE e (U-1) X)
 | OddU => oddL k e U M X | EvenU => false end.
Fixpoint l_upT k X (tb:nat->le) (i:nat) (M:Z) (us:list (Z*rkind)) : bool := match us with
 | nil => true | (U,kd)::us' => l_rowT k X i U M kd (tb (S (S i))) &&& l_upT k X tb (S i) ((U-9)/4) us' end.
Definition l_thirdT k X (U M:Z) (kd:rkind) (e:le) : bool := match kd with
 | Norm => bigT k U &&& l_cutE e U M X | OddU => oddL k e U M X | EvenU => l_evenRowE k e U M X end.
End Kinds.
Local Ltac kinds := first [apply m_oddRowS;rels|apply m_oddRowS3;rels|rows1].
Lemma m_upT0 k X tb tb' (H:forall j,rel (tb j) (tb' j)) us : forall i M,l_upT l_oddRowS k X tb i M us=true -> lin3ya0_z_xe2_num.upT k X tb' i M us=true.
Proof. induction us as [|[U kd] us IH];intros i M;[auto|]. cbn [l_upT lin3ya0_z_xe2_num.upT]. apply and_m;[|apply IH]. unfold l_rowT,lin3ya0_z_xe2_num.rowT. destruct kd;mono kinds. Qed.
Lemma m_upT3 k X tb tb' (H:forall j,rel (tb j) (tb' j)) us : forall i M,l_upT l_oddRowS3 k X tb i M us=true -> lin3ya3_z_xe2_num.upT k X tb' i M us=true.
Proof. induction us as [|[U kd] us IH];intros i M;[auto|]. cbn [l_upT lin3ya3_z_xe2_num.upT]. apply and_m;[|apply IH]. unfold l_rowT,lin3ya3_z_xe2_num.rowT. destruct kd;mono kinds. Qed.
Lemma m_thirdT0 k X U M kd o e : rel o e -> l_thirdT l_oddRowS k X U M kd o=true -> lin3ya0_z_xe2_num.thirdT k X U M kd e=true. Proof. intro R. unfold l_thirdT,lin3ya0_z_xe2_num.thirdT. destruct kd;mono kinds. Qed.
Lemma m_thirdT3 k X U M kd o e : rel o e -> l_thirdT l_oddRowS3 k X U M kd o=true -> lin3ya3_z_xe2_num.thirdT k X U M kd e=true. Proof. intro R. unfold l_thirdT,lin3ya3_z_xe2_num.thirdT. destruct kd;mono kinds. Qed.
Definition l_uniRowsT (k z:nat) (r:UniLevel) : bool :=
 let X:=scaleT k in let F:=((uC r-12)/4)%Z in let tb:=tabV k X (1+z) in let U2:=fst (uTwo r) in let k2:=snd (uTwo r) in
 match uRows r with nil => false | (U3,k3)::us =>
  let M4:=((U3-9)/4)%Z in let vs:=fill (S z) M4 us in let M3:=((U2-9)/4)%Z in let f2:=twoFront k2 U2 in let f3:=nextF f2 U3 M3 k3 in
  (9<=?U2)%Z &&& l_twoT k X F U2 k2 (getL k X tb 0) &&& l_thirdT l_oddRowS k X U3 M3 k3 (getL k X tb 1) &&& endT f3 (lin3xe2_num.upF f3 M4 vs) &&& l_upT l_oddRowS k X (getL k X tb) 0 M4 vs end.
Definition l_tailT (k z:nat) (X U2:Z) (f2:lin3f27_link.front) (rows:list (Z*rkind)) : bool := match rows with nil => false | (U3,k3)::us =>
 let M4:=((U3-9)/4)%Z in let vs:=lin3xe2_reg.fill (S z) M4 us in let M3:=((U2-9)/4)%Z in let f3:=nextF f2 U3 M3 k3 in let tb:=tabV k X (1+z) in
 (9<=?U2)%Z &&& l_thirdT l_oddRowS3 k X U3 M3 k3 (getL k X tb 1) &&& lin3xe2_reg.endT f3 (lin3xe2_num.upF f3 M4 vs) &&& l_upT l_oddRowS3 k X (getL k X tb) 0 M4 vs end.
Definition l_secT (k:nat) (X F U:Z) (kd:secKind) : bool := match kd with
 | SPaid => bigT k U &&& l_cutE (dirL k X 0) U (F+1)%Z X
 | SOdd => if l_oddF k X F U then true else if l_oddAF k X F U then true else l_odd20F k X F U
 | SEven => l_evenRowE k (dirL k X 0) U (F+1)%Z X
 | STight => (2*(8*Z.of_nat k+64)<=?U)%Z &&& l_paidF k X F U
 | SZero => false end.
Lemma m_uniRowsT k z r : l_uniRowsT k z r=true -> lin3ya0_z_xe2_reg.uniRowsT k z r=true.
Proof. unfold l_uniRowsT,lin3ya0_z_xe2_reg.uniRowsT. cbv zeta. destruct (uRows r) as [|[U3 k3] us];[auto|]. mono ltac:(first [apply m_twoT;rels|apply m_thirdT0;rels|apply m_upT0;rels]). Qed.
Lemma m_tailT k z X U2 f2 rows : l_tailT k z X U2 f2 rows=true -> lin3ya3_z_xs4_reg.tailT k z X U2 f2 rows=true.
Proof. unfold l_tailT,lin3ya3_z_xs4_reg.tailT. destruct rows as [|[U3 k3] us];[auto|]. cbv zeta. mono ltac:(first [apply m_thirdT3;rels|apply m_upT3;rels]). Qed.
Lemma m_secT k X F U kd : l_secT k X F U kd=true -> lin3ya3_z_xs4_reg.secT k X F U kd=true.
Proof. unfold l_secT,lin3ya3_z_xs4_reg.secT. destruct kd;mono ltac:(first [apply m_oddF|apply m_oddAF|apply m_odd20F|apply m_paidF|rows1]). Qed.
(* a row two at a ZERO second visit: the base's (lin3ya0_z_xi2_num) and the short one of lin3ya3 *)
Lemma safe_t k j U X : l_safeE (dirL k X j) U X=true -> safeT k j U X=true. Proof. rewrite <-safe_e. apply m_safeE,rel_dir. Qed.
Lemma zero_t k j U X : l_zeroE (dirL k X j) U X=true -> zeroT k j U X=true. Proof. rewrite <-zero_e. apply m_zeroE,rel_dir. Qed.
Lemma high_t k j U I X : l_highE (dirL k X j) U I X=true -> highT k j U I X=true. Proof. rewrite <-high_e. apply m_highE,rel_dir. Qed.
Lemma over3_t k j U I X : l_over3E (dirL k X j) U I X=true -> lin3ya0_z_w48_c_w18_two.over3T k j U I X=true. Proof. rewrite <-over3_e. apply m_over3E,rel_dir. Qed.
Lemma under_t k j U I X : l_underE (dirL k X j) U I X=true -> lin3ya0_z_w48_c_w17_two.underT k j U I X=true. Proof. rewrite <-under_e. apply m_underE,rel_dir. Qed.
Lemma cap5_e k j U I X : cap5W (direct k X j) U I X=lin3ya0_z_xi2_num.cap5T k j U I X.
Proof. unfold cap5W,gUe,direct,entOf. cbn [eMU eLU eMD eLD eKU eKL eTD eTU]. rewrite lz,leZ_eq. unfold lin3ya0_z_xi2_num.cap5T,topD,gU. reflexivity. Qed.
Lemma cap5_t k j U I X : l_cap5W (dirL k X j) U I X=true -> lin3ya0_z_xi2_num.cap5T k j U I X=true. Proof. rewrite <-cap5_e. apply m_cap5W,rel_dir. Qed.
Lemma andb_m (a b a' b':bool) : (a=true->a'=true) -> (b=true->b'=true) -> (a&&b)%bool=true -> (a'&&b')%bool=true. Proof. exact (and_m a b a' b'). Qed.
Ltac monoT := lazymatch goal with |- (_&&_)%bool=true -> _ => apply andb_m;monoT | |- ?x=true -> ?x=true => exact (same_m x) | |- _ => first [apply safe_t|apply zero_t|apply high_t|apply over3_t|apply under_t|apply cap5_t] end.
Definition l_zeroRowT k (U M X:Z) : bool := let e:=dirL k X 0 in
 (l_safeE e (U-1) X && l_over3E e U (U/2) X && l_underE e U (U/2) X && l_cap5W e U (U/2) X
  && l_highE e (U+1) ((U+1)/2) X && l_highE e (U+1) ((U+1)/2-2) X && l_zeroE e (M-1) X
  && (U mod 4=?0) && (U+2<=?M) && (2*(16*Z.of_nat k+80)<=?U))%Z%bool.
Definition l_zeroRowS k (U M X:Z) : bool := let e:=dirL k X 0 in
 (l_safeE e (U-1) X && l_over3E e U (U/2) X && l_cap5W e U (U/2) X && (U mod 4=?0) && (U+2<=?M) && (2*(16*Z.of_nat k+80)<=?U))%Z%bool.
Lemma m_zeroRowT k U M X : l_zeroRowT k U M X=true -> lin3ya0_z_xi2_num.zeroRowT k U M X=true. Proof. unfold l_zeroRowT,lin3ya0_z_xi2_num.zeroRowT. cbv zeta. monoT. Qed.
Lemma m_zeroRowS k U M X : l_zeroRowS k U M X=true -> lin3ya3_z_exv_num.zeroRowS k U M X=true. Proof. unfold l_zeroRowS,lin3ya3_z_exv_num.zeroRowS. cbv zeta. monoT. Qed.
(* THE EQUAL FORMS *)
Definition v_w48_fast_levelF k z X F U2 U3 U4 us : bool := if l_levelF k z X F U2 U3 U4 us then true else lin3ya0_z_xg8_reg.q_w48_fast_levelF k z X F U2 U3 U4 us.
Lemma v_w48_fast_levelF_ok k z X F U2 U3 U4 us : v_w48_fast_levelF k z X F U2 U3 U4 us=levelF k z X F U2 U3 U4 us. Proof. unfold v_w48_fast_levelF. rewrite lin3ya0_z_xg8_reg.q_w48_fast_levelF_ok. apply keep,m_levelF. Qed.
Definition v_w48_fast_restF k z X U2 U3 U4 us : bool := if l_restF k z X U2 U3 U4 us then true else lin3ya0_z_xg8_reg.q_w48_fast_restF k z X U2 U3 U4 us.
Lemma v_w48_fast_restF_ok k z X U2 U3 U4 us : v_w48_fast_restF k z X U2 U3 U4 us=restF k z X U2 U3 U4 us. Proof. unfold v_w48_fast_restF. rewrite lin3ya0_z_xg8_reg.q_w48_fast_restF_ok. apply keep,m_restF. Qed.
Definition v_w48_fast_restUF k z X U2 U3 U4 us : bool := if l_restUF k z X U2 U3 U4 us then true else lin3ya0_z_xg8_reg.q_w48_fast_restUF k z X U2 U3 U4 us.
Lemma v_w48_fast_restUF_ok k z X U2 U3 U4 us : v_w48_fast_restUF k z X U2 U3 U4 us=restUF k z X U2 U3 U4 us. Proof. unfold v_w48_fast_restUF. rewrite lin3ya0_z_xg8_reg.q_w48_fast_restUF_ok. apply keep,m_restUF. Qed.
Definition v_w54_wfast_levelEF k z X F U2 U3 U4 us : bool := if l_levelEF k z X F U2 U3 U4 us then true else lin3ya0_z_xg8_reg.q_w54_wfast_levelEF k z X F U2 U3 U4 us.
Lemma v_w54_wfast_levelEF_ok k z X F U2 U3 U4 us : v_w54_wfast_levelEF k z X F U2 U3 U4 us=lin3ya0_z_w54_wfast.levelEF k z X F U2 U3 U4 us. Proof. unfold v_w54_wfast_levelEF. rewrite lin3ya0_z_xg8_reg.q_w54_wfast_levelEF_ok. apply keep,m_levelEF. Qed.
Definition v_y03_level_paidF k X F U : bool := if l_paidF k X F U then true else lin3ya0_z_xg8_reg.q_y03_level_paidF k X F U.
Lemma v_y03_level_paidF_ok k X F U : v_y03_level_paidF k X F U=lin3ya0_z_y03_level.paidF k X F U. Proof. unfold v_y03_level_paidF. rewrite lin3ya0_z_xg8_reg.q_y03_level_paidF_ok. apply keep,m_paidF. Qed.
Definition v_y03_level_oddF k X F U : bool := if l_oddF k X F U then true else lin3ya0_z_xg8_reg.q_y03_level_oddF k X F U.
Lemma v_y03_level_oddF_ok k X F U : v_y03_level_oddF k X F U=lin3ya0_z_y03_level.oddF k X F U. Proof. unfold v_y03_level_oddF. rewrite lin3ya0_z_xg8_reg.q_y03_level_oddF_ok. apply keep,m_oddF. Qed.
Definition v_y03_level_lowF k X F U : bool := if l_lowF k X F U then true else lin3ya0_z_xg8_reg.q_y03_level_lowF k X F U.
Lemma v_y03_level_lowF_ok k X F U : v_y03_level_lowF k X F U=lin3ya0_z_y03_level.lowF k X F U. Proof. unfold v_y03_level_lowF. rewrite lin3ya0_z_xg8_reg.q_y03_level_lowF_ok. apply keep,m_lowF. Qed.
Definition v_xe6_odd_oddAF k X F U : bool := if l_oddAF k X F U then true else lin3ya0_z_xg8_high.q_xe6_odd_oddAF k X F U.
Lemma v_xe6_odd_oddAF_ok k X F U : v_xe6_odd_oddAF k X F U=lin3ya0_z_xe6_odd.oddAF k X F U. Proof. unfold v_xe6_odd_oddAF. rewrite lin3ya0_z_xg8_high.q_xe6_odd_oddAF_ok. apply keep,m_oddAF. Qed.
Definition v_xe2_reg_uniRowsT k z r : bool := if l_uniRowsT k z r then true else lin3ya0_z_xg8_high.q_xe2_reg_uniRowsT k z r.
Lemma v_xe2_reg_uniRowsT_ok k z r : v_xe2_reg_uniRowsT k z r=lin3ya0_z_xe2_reg.uniRowsT k z r. Proof. unfold v_xe2_reg_uniRowsT. rewrite lin3ya0_z_xg8_high.q_xe2_reg_uniRowsT_ok. apply keep,m_uniRowsT. Qed.
Definition v_xs4_reg_tailT k z X U2 f2 rows : bool := if l_tailT k z X U2 f2 rows then true else lin3ya3_z_xs4_fast.q_xs4_reg_tailT k z X U2 f2 rows.
Lemma v_xs4_reg_tailT_ok k z X U2 f2 rows : v_xs4_reg_tailT k z X U2 f2 rows=lin3ya3_z_xs4_reg.tailT k z X U2 f2 rows. Proof. unfold v_xs4_reg_tailT. rewrite lin3ya3_z_xs4_fast.q_xs4_reg_tailT_ok. apply keep,m_tailT. Qed.
Definition v_xs4_reg_secT k X F U kd : bool := if l_secT k X F U kd then true else lin3ya3_z_xs4_fast.q_xs4_reg_secT k X F U kd.
Lemma v_xs4_reg_secT_ok k X F U kd : v_xs4_reg_secT k X F U kd=lin3ya3_z_xs4_reg.secT k X F U kd. Proof. unfold v_xs4_reg_secT. rewrite lin3ya3_z_xs4_fast.q_xs4_reg_secT_ok. apply keep,m_secT. Qed.
Definition v_xi2_num_zeroRowT k U M X : bool := if l_zeroRowT k U M X then true else lin3ya0_z_xm2_fastgen.q_xi2_num_zeroRowT k U M X.
Lemma v_xi2_num_zeroRowT_ok k U M X : v_xi2_num_zeroRowT k U M X=lin3ya0_z_xi2_num.zeroRowT k U M X. Proof. unfold v_xi2_num_zeroRowT. rewrite lin3ya0_z_xm2_fastgen.q_xi2_num_zeroRowT_ok. apply keep,m_zeroRowT. Qed.
Definition v_exv_num_zeroRowS k U M X : bool := if l_zeroRowS k U M X then true else lin3ya3_z_xu1_fastgen.q_exv_num_zeroRowS k U M X.
Lemma v_exv_num_zeroRowS_ok k U M X : v_exv_num_zeroRowS k U M X=lin3ya3_z_exv_num.zeroRowS k U M X. Proof. unfold v_exv_num_zeroRowS. rewrite lin3ya3_z_xu1_fastgen.q_exv_num_zeroRowS_ok. apply keep,m_zeroRowS. Qed.
(* one cut row / even row on its own entry, by number: for the tests that hold `cutE (direct k X j)` *)
Definition v_cutD (j:nat) k X U M X' : bool := if l_cutE (dirL k X j) U M X' then true else lin3ya0_z_xg8_reg.q_w48_fast_cutE (lin3ya0_z_xg8_reg.q_w48_fast_direct k X j) U M X'.
Lemma v_cutD_ok j k X U M X' : v_cutD j k X U M X'=lin3ya0_z_xg8_reg.q_w48_fast_cutE (lin3ya0_z_xg8_reg.q_w48_fast_direct k X j) U M X'.
Proof. unfold v_cutD. rewrite lin3ya0_z_xg8_reg.q_w48_fast_cutE_ok,lin3ya0_z_xg8_reg.q_w48_fast_direct_ok. apply keep. exact (m_cutE _ _ _ _ _ (rel_dir k X j)). Qed.
Definition v_evenD (j:nat) k k' X U M X' : bool := if l_evenRowE k (dirL k' X j) U M X' then true else lin3ya0_z_xg8_reg.q_w54_wfast_evenRowE k (lin3ya0_z_xg8_reg.q_w48_fast_direct k' X j) U M X'.
Lemma v_evenD_ok j k k' X U M X' : v_evenD j k k' X U M X'=lin3ya0_z_xg8_reg.q_w54_wfast_evenRowE k (lin3ya0_z_xg8_reg.q_w48_fast_direct k' X j) U M X'.
Proof. unfold v_evenD. rewrite lin3ya0_z_xg8_reg.q_w54_wfast_evenRowE_ok,lin3ya0_z_xg8_reg.q_w48_fast_direct_ok. apply keep. exact (m_evenRowE _ _ _ _ _ _ (rel_dir k' X j)). Qed.
Definition v_w48_c_w11_tests_zeroT k j U X : bool := if l_zeroE (dirL k X j) U X then true else lin3ya0_z_xm2_fastgen.q_w48_c_w11_tests_zeroT k j U X.
Lemma v_w48_c_w11_tests_zeroT_ok k j U X : v_w48_c_w11_tests_zeroT k j U X=zeroT k j U X. Proof. unfold v_w48_c_w11_tests_zeroT. rewrite lin3ya0_z_xm2_fastgen.q_w48_c_w11_tests_zeroT_ok. apply keep,zero_t. Qed.
End WidthS.
