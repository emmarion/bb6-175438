(* lin3ya2_wlog: lin3xt5_log FOR ANY NUMBER WIDTH of the base lin3ya0 and ANY PRECISION p with 130 <= p <= width-2 (there: width 1024, p <= 1022), and WITHOUT A BOUND ON THE EXPONENT (there: exponents of at most p-130 bits, i.e. dates up to 870 bits).
   Er l: error in units of 2^-p of one power whose exponent has at most l+1 bits.  Written by work/lin3ya2/mkw.py from the text of lin3xt5_log; the lemmas on integers there are used as they are. *)
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3w08_pow lin3w48_fast lin3ya0_width lin3ya0_z_w48_fast.
From L3 Require Import lin3w48_pow lin3w48_c_w11_tests lin3xt5_log lin3ya0_z_w48_pow.
Local Open Scope Z_scope.
Section Prec.
Context {wdt:lin3ya0_width.Width}.
Lemma leZ_full f g : pos f -> pos g -> 2<=baseW -> fst f<=2^baseW -> fst g<=2^baseW -> val f<=val g -> lin3ya0_z_w48_fast.leZ f g=true.
Proof.
 intros (A & B) (C & D) W2 MF MG V.  unfold lin3ya0_z_w48_fast.leZ,val in *. fold baseW.
 assert (N1:0<2^snd f) by (apply Z.pow_pos_nonneg;lia). assert (N2:0<2^snd g) by (apply Z.pow_pos_nonneg;lia).
 destruct (Z.leb_spec (snd f) (snd g)) as [L|L].
 - apply Z.leb_le. destruct (Z.le_gt_cases (snd g-snd f) (baseW+1376)) as [T|T].
   + rewrite Z.min_r by exact T. apply (Z.mul_le_mono_pos_r _ _ _ N1). rewrite <-Z.mul_assoc,<-Z.pow_add_r by lia. replace (snd g-snd f+snd f) with (snd g) by lia. exact V.
   + rewrite Z.min_l by lia. apply (Z.le_trans _ _ _ MF). apply (Z.le_trans _ (1*2^(baseW+1376)));[rewrite Z.mul_1_l;apply Z.pow_le_mono_r;lia|]. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|exact C].
 - assert (V2:fst f*2^(snd f-snd g)<=fst g).
   { apply (Z.mul_le_mono_pos_r _ _ _ N2). rewrite <-Z.mul_assoc,<-Z.pow_add_r by lia. replace (snd f-snd g+snd g) with (snd f) by lia. exact V. }
   destruct (Z.leb_spec (snd f-snd g) (baseW+1376)) as [T|T];[apply Z.leb_le;exact V2|]. exfalso.
   assert (2^baseW<2^(snd f-snd g)) by (apply Z.pow_lt_mono_r;lia). nia.
Qed.
Variable p : Z.
Hypothesis p_low : 130<=p.
Hypothesis p_high : p+2<=baseW.
Local Notation P := (2^p).
Lemma P_pos : 0<P. Proof. apply Z.pow_pos_nonneg;lia. Qed.
Lemma P_nn : 0<=P. Proof. pose proof P_pos. lia. Qed.
Local Notation loss := (loss p).
Lemma loss_pos W : 1<=loss W.
Proof. unfold lin3xt5_log.loss. destruct (Z.leb_spec (p+2) W) as [L|L];[lia|]. pose proof (Z.pow_pos_nonneg 2 (p+2-W) eq_refl ltac:(lia)). lia. Qed.
Lemma loss_big W : p+2<=W -> loss W=1. Proof. intro H. unfold lin3xt5_log.loss. rewrite (proj2 (Z.leb_le _ _) H). reflexivity. Qed.
Lemma step_up W : 2<=W -> (2^(W-1)+1)^P<=2^loss W*(2^(W-1))^P.
Proof.
 intro H. pose proof P_pos as PP. assert (N:0<2^(W-1)) by (apply Z.pow_pos_nonneg;lia).
 unfold lin3xt5_log.loss. destruct (Z.leb_spec (p+2) W) as [L|L].
 - change (2^1) with 2. apply half_up;[lia|lia|]. rewrite <-(Z.pow_1_r 2) at 1. rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
 - assert (E:P=2^(W-2)*2^(p+2-W)) by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
   assert (Q1:0<=2^(W-2)) by (apply Z.pow_nonneg;lia). assert (Q2:0<=2^(p+2-W)) by (apply Z.pow_nonneg;lia).
   rewrite E,!(Z.pow_mul_r _ (2^(W-2))) by assumption. rewrite <-Z.pow_mul_l. apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|].
   apply half_up;[lia|exact Q1|]. rewrite <-(Z.pow_1_r 2) at 1. rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
Lemma step_dn W : 2<=W -> (2^(W-1))^P<=2^loss W*(2^(W-1)-1)^P.
Proof.
 intro H. pose proof P_pos as PP. assert (N:0<2^(W-1)) by (apply Z.pow_pos_nonneg;lia).
 unfold lin3xt5_log.loss. destruct (Z.leb_spec (p+2) W) as [L|L].
 - change (2^1) with 2. apply half_dn;[lia|lia|]. rewrite <-(Z.pow_1_r 2) at 1. rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
 - assert (E:P=2^(W-2)*2^(p+2-W)) by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
   assert (Q1:0<=2^(W-2)) by (apply Z.pow_nonneg;lia). assert (Q2:0<=2^(p+2-W)) by (apply Z.pow_nonneg;lia).
   rewrite E,!(Z.pow_mul_r _ (2^(W-2))) by assumption. rewrite <-Z.pow_mul_l. apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|].
   apply half_dn;[lia|exact Q1|]. rewrite <-(Z.pow_1_r 2) at 1. rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
Lemma ratio_up W x y : 2<=W -> 0<=x -> 0<=y -> y*2^(W-1)<=x*(2^(W-1)+1) -> y^P<=2^loss W*x^P.
Proof.
 intros H X Y L. assert (N:0<2^(W-1)) by (apply Z.pow_pos_nonneg;lia). pose proof P_pos as PP.
 assert (NP:0<(2^(W-1))^P) by (apply Z.pow_pos_nonneg;lia).
 apply (Z.mul_le_mono_pos_r _ _ _ NP). rewrite <-Z.pow_mul_l. apply (Z.le_trans _ ((x*(2^(W-1)+1))^P)).
 - apply Z.pow_le_mono_l. split;[apply Z.mul_nonneg_nonneg;lia|exact L].
 - rewrite Z.pow_mul_l. replace (2^loss W*x^P*(2^(W-1))^P) with (x^P*(2^loss W*(2^(W-1))^P)) by ring.
   apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;exact X|exact (step_up W H)].
Qed.
Lemma ratio_dn W x y : 2<=W -> 0<=x -> 0<=y -> x*(2^(W-1)-1)<=y*2^(W-1) -> x^P<=2^loss W*y^P.
Proof.
 intros H X Y L. assert (N:0<2^(W-1)) by (apply Z.pow_pos_nonneg;lia). pose proof P_pos as PP.
 assert (NP:0<(2^(W-1))^P) by (apply Z.pow_pos_nonneg;lia).
 apply (Z.mul_le_mono_pos_r _ _ _ NP). apply (Z.le_trans _ (x^P*(2^loss W*(2^(W-1)-1)^P))).
 - apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;exact X|exact (step_dn W H)].
 - replace (x^P*(2^loss W*(2^(W-1)-1)^P)) with (2^loss W*(x*(2^(W-1)-1))^P) by (rewrite Z.pow_mul_l;ring).
   rewrite <-Z.mul_assoc,<-Z.pow_mul_l. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|].
   apply Z.pow_le_mono_l. split;[apply Z.mul_nonneg_nonneg;lia|exact L].
Qed.
Local Notation up := (up p).
Local Notation dn := (dn p).
Lemma vP f : pos f -> 1<=(val f)^P.
Proof. intro H. pose proof (val_pos f H) as V. pose proof P_pos. rewrite <-(Z.pow_1_l P) by lia. apply Z.pow_le_mono_l. lia. Qed.
Lemma up_nn f a : up f a -> 0<=a.
Proof. intros (A & B). pose proof (vP f A). destruct (Z.lt_ge_cases a 0) as [L|L];[rewrite (Z.pow_neg_r 2 a L) in B;lia|exact L]. Qed.
Lemma up_mono f a b : up f a -> a<=b -> up f b.
Proof. intros H L. pose proof (up_nn _ _ H). destruct H as (A & B). split;[exact A|]. apply (Z.le_trans _ _ _ B). apply Z.pow_le_mono_r;lia. Qed.
Lemma dn_mono f a b : dn f a -> b<=a -> dn f b.
Proof. intros (A & B) L. split;[exact A|]. refine (Z.le_trans _ _ _ _ B). apply Z.pow_le_mono_r;lia. Qed.
Lemma up_two n : 0<=n -> up (1,n) (n*P).
Proof. intro N. pose proof P_pos. split;[split;cbn [fst snd];lia|]. unfold val. cbn [fst snd]. rewrite Z.mul_1_l,<-Z.pow_mul_r by lia. lia. Qed.
Lemma dn_two n : 0<=n -> dn (1,n) (n*P).
Proof. intro N. pose proof P_pos. split;[split;cbn [fst snd];lia|]. unfold val. cbn [fst snd]. rewrite Z.mul_1_l,<-Z.pow_mul_r by lia. rewrite Z.max_r by nia. lia. Qed.
Lemma up_mulW W f g a b : 2<=W -> up f a -> up g b -> up (mulUW W f g) (a+b+loss W).
Proof.
 intros H F G. pose proof (up_nn _ _ F) as A0. pose proof (up_nn _ _ G) as B0. destruct F as (F & A). destruct G as (G & B).
 destruct (mulF_pos f g F G) as (O & E). destruct (upW_shape W _ H O) as (O2 & _ & R). split;[exact O2|]. pose proof (val_pos _ F). pose proof (val_pos _ G). pose proof (val_pos _ O2). pose proof (loss_pos W) as L1.
 unfold mulUW. rewrite E in R. apply (ratio_up W) in R;[|exact H|nia|lia]. apply (Z.le_trans _ _ _ R). rewrite Z.pow_mul_l,(Z.add_comm (a+b)),Z.pow_add_r,Z.pow_add_r by lia.
 apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|]. apply Z.mul_le_mono_nonneg;try assumption;apply Z.pow_nonneg;lia.
Qed.
Lemma dn_mulW W f g a b : 2<=W -> dn f a -> dn g b -> dn (mulDW W f g) (a+b-loss W).
Proof.
 intros H (F & A) (G & B).
 destruct (mulF_pos f g F G) as (O & E). destruct (dnW_shape W _ H O) as (O2 & _ & R & _). split;[exact O2|]. pose proof (val_pos _ F). pose proof (val_pos _ G). pose proof (val_pos _ O2). pose proof (loss_pos W) as L1.
 destruct (Z.le_gt_cases (a+b-loss W) 0) as [N|N];[rewrite Z.max_l by exact N;change (2^0) with 1;apply vP;exact O2|].
 unfold mulDW. rewrite E in R. apply (ratio_dn W) in R;[|exact H|nia|lia].
 apply (Z.mul_le_mono_pos_l _ _ (2^loss W));[apply Z.pow_pos_nonneg;lia|]. refine (Z.le_trans _ _ _ _ R). rewrite <-Z.pow_add_r,Z.pow_mul_l by lia.
 apply (Z.le_trans _ (2^Z.max 0 a*2^Z.max 0 b));[rewrite <-Z.pow_add_r by lia;apply Z.pow_le_mono_r;lia|]. apply Z.mul_le_mono_nonneg;try assumption;apply Z.pow_nonneg;lia.
Qed.
Lemma up_mul f g a b : up f a -> up g b -> up (mulU f g) (a+b+1).
Proof. intros F G. rewrite <-(loss_big baseW) by lia. apply up_mulW;[lia|exact F|exact G]. Qed.
Lemma dn_mul f g a b : dn f a -> dn g b -> dn (mulD f g) (a+b-1).
Proof. intros F G. rewrite <-(loss_big baseW) by lia. apply dn_mulW;[lia|exact F|exact G]. Qed.
Lemma up_round W f a : 2<=W -> up f a -> up (upW W f) (a+loss W).
Proof.
 intros H F. pose proof (up_nn _ _ F) as A0. destruct F as (F & A). destruct (upW_shape W _ H F) as (O2 & _ & R). split;[exact O2|]. pose proof (val_pos _ F). pose proof (val_pos _ O2). pose proof (loss_pos W).
 apply (ratio_up W) in R;[|exact H|lia|lia]. apply (Z.le_trans _ _ _ R). rewrite Z.add_comm,Z.pow_add_r by lia. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact A].
Qed.
Lemma dn_ratio W f g a : 2<=W -> dn f a -> pos g -> val f*(2^(W-1)-1)<=val g*2^(W-1) -> dn g (a-loss W).
Proof.
 intros H (F & A) O2 R. split;[exact O2|]. pose proof (val_pos _ F). pose proof (val_pos _ O2). pose proof (loss_pos W).
 destruct (Z.le_gt_cases (a-loss W) 0) as [N|N];[rewrite Z.max_l by exact N;change (2^0) with 1;apply vP;exact O2|].
 apply (ratio_dn W) in R;[|exact H|lia|lia]. apply (Z.mul_le_mono_pos_l _ _ (2^loss W));[apply Z.pow_pos_nonneg;lia|]. refine (Z.le_trans _ _ _ _ R). rewrite <-Z.pow_add_r by lia.
 refine (Z.le_trans _ _ _ _ A). apply Z.pow_le_mono_r;lia.
Qed.
Lemma dn_round W f a : 2<=W -> dn f a -> dn (dnW W f) (a-loss W).
Proof. intros H F. destruct (dnW_shape W _ H (proj1 F)) as (O2 & _ & R & _). exact (dn_ratio W f _ a H F O2 R). Qed.
Lemma up_ladder W f a n : 2<=W -> up f a -> up (powUW W f n) (Z.pos n*a+2*(Z.pos n-1)*loss W).
Proof.
 intros H F. pose proof (loss_pos W) as L. induction n as [q IH|q IH|];cbn [powUW];cbv zeta.
 - refine (up_mono _ _ _ (up_mulW W _ _ _ _ H F (up_mulW W _ _ _ _ H IH IH)) _). rewrite Pos2Z.inj_xI. nia.
 - refine (up_mono _ _ _ (up_mulW W _ _ _ _ H IH IH) _). rewrite Pos2Z.inj_xO. nia.
 - refine (up_mono _ _ _ F _). lia.
Qed.
Lemma dn_ladder W f a n : 2<=W -> dn f a -> dn (powDW W f n) (Z.pos n*a-2*(Z.pos n-1)*loss W).
Proof.
 intros H F. pose proof (loss_pos W) as L. induction n as [q IH|q IH|];cbn [powDW];cbv zeta.
 - refine (dn_mono _ _ _ (dn_mulW W _ _ _ _ H F (dn_mulW W _ _ _ _ H IH IH)) _). rewrite Pos2Z.inj_xI. nia.
 - refine (dn_mono _ _ _ (dn_mulW W _ _ _ _ H IH IH) _). rewrite Pos2Z.inj_xO. nia.
 - refine (dn_mono _ _ _ F _). lia.
Qed.
(* error of one power with exponent below 2^(l+1): 2^-124 of a bit while the exponent has at most p-128 bits, 8 units per unit of the exponent beyond.  No bound on the exponent *)
Definition Er (l:Z) : Z := 2^Z.max (p-124) (l+3).
Lemma Er_pos l : 1<=Er l. Proof. unfold Er. pose proof (Z.pow_pos_nonneg 2 (Z.max (p-124) (l+3)) eq_refl ltac:(lia)). lia. Qed.
Lemma Er_mono l m : l<=m -> Er l<=Er m. Proof. intro H. unfold Er. apply Z.pow_le_mono_r;lia. Qed.
Lemma ladder_loss n l : Z.log2 (Z.pos n)<=l -> 3*Z.pos n*loss (expW n)<=Er l.
Proof.
 intro H. apply (Z.le_trans _ (Er (Z.log2 (Z.pos n))));[|apply Er_mono;exact H]. clear l H. pose proof (Z.log2_nonneg (Z.pos n)) as G. unfold expW.
 assert (S:Z.pos (Pos.size n)=Z.log2 (Z.pos n)+1) by (destruct n;cbn [Z.log2 Pos.size];lia).
 rewrite S. pose proof (proj2 (Z.log2_spec (Z.pos n) eq_refl)) as T. set (l:=Z.log2 (Z.pos n)) in *. unfold lin3xt5_log.loss,Er. destruct (Z.leb_spec (p+2) (l+1+128)) as [L|L].
 - apply (Z.le_trans _ (2^(l+3)));[|apply Z.pow_le_mono_r;lia]. replace (l+3) with (Z.succ l+2) by lia. rewrite Z.pow_add_r by lia. change (2^2) with 4. lia.
 - replace (p+2-(l+1+128)) with (p-127-l) by lia. apply (Z.le_trans _ (2^(p-124)));[|apply Z.pow_le_mono_r;lia].
   assert (Q:0<2^(p-127-l)) by (apply Z.pow_pos_nonneg;lia).
   apply (Z.le_trans _ (3*(2^Z.succ l*2^(p-127-l))));[nia|]. rewrite <-Z.pow_add_r by lia. replace (Z.succ l+(p-127-l)) with (p-126) by lia.
   replace (p-124) with (p-126+2) by lia. rewrite (Z.pow_add_r 2 (p-126)) by lia. pose proof (Z.pow_pos_nonneg 2 (p-126) eq_refl ltac:(lia)). lia.
Qed.
Lemma expW_two n : 2<=expW n. Proof. unfold expW. lia. Qed.
Lemma up_pow f a n l : Z.log2 (Z.pos n)<=l -> up f a -> up (powU f n) (Z.pos n*a+Er l).
Proof.
 intros H F. pose proof (ladder_loss n l H) as L. pose proof (loss_pos (expW n)). pose proof (expW_two n) as W2.
 refine (up_mono _ _ _ (up_ladder _ _ _ n W2 (up_round _ _ _ W2 F)) _). nia.
Qed.
Lemma dn_pow f a n l : Z.log2 (Z.pos n)<=l -> dn f a -> dn (powD f n) (Z.pos n*a-Er l).
Proof.
 intros H F. pose proof (ladder_loss n l H) as L. pose proof (loss_pos (expW n)). pose proof (expW_two n) as W2.
 refine (dn_mono _ _ _ (dn_ladder _ _ _ n W2 (dn_round _ _ _ W2 F)) _). nia.
Qed.
Lemma up_zp f a n l : 0<=n -> Z.log2 n<=l -> up f a -> up (zpU f n) (n*a+Er l).
Proof.
 intros N H F. pose proof (Er_pos l). destruct n as [|n|n];[|exact (up_pow f a n l H F)|lia]. cbn [zpU].
 split;[split;cbn [fst snd];lia|]. change (val (1,0)) with 1. rewrite Z.pow_1_l by apply P_nn. change 1 with (2^0). apply Z.pow_le_mono_r;lia.
Qed.
Lemma dn_zp f a n l : 0<=n -> Z.log2 n<=l -> dn f a -> dn (zpD f n) (n*a-Er l).
Proof.
 intros N H F. pose proof (Er_pos l). destruct n as [|n|n];[|exact (dn_pow f a n l H F)|lia]. cbn [zpD].
 split;[split;cbn [fst snd];lia|]. change (val (1,0)) with 1. rewrite Z.pow_1_l by apply P_nn. rewrite Z.max_l by lia. lia.
Qed.
(* the comparison itself *)
Theorem leZ_log f1 f2 g1 g2 a b : up (mulU f1 f2) a -> dn (mulD g1 g2) b -> pos f1 -> pos f2 -> pos g1 -> pos g2 -> a<=b -> lin3ya0_z_w48_fast.leZ (mulU f1 f2) (mulD g1 g2)=true.
Proof.
 intros (F & A) (G & B) F1 F2 G1 G2 L. assert (W2:2<=baseW) by lia. apply leZ_full;[exact F|exact G|lia| | |].
 - exact (proj1 (proj2 (upW_shape baseW _ W2 (proj1 (mulF_pos _ _ F1 F2))))).
 - exact (proj1 (proj2 (dnW_shape baseW _ W2 (proj1 (mulF_pos _ _ G1 G2))))).
 - pose proof P_pos as PP. pose proof (val_pos _ F) as VF. pose proof (val_pos _ G) as VG. destruct (Z.le_gt_cases (val (mulU f1 f2)) (val (mulD g1 g2))) as [Y|Y];[exact Y|exfalso].
   assert (V0:0<=val (mulD g1 g2)<val (mulU f1 f2)) by lia. pose proof (Z.pow_lt_mono_l _ _ P PP V0) as Z0. apply (Z.lt_irrefl ((val (mulD g1 g2))^P)). apply (Z.lt_le_trans _ _ _ Z0).
   apply (Z.le_trans _ _ _ A). refine (Z.le_trans _ _ _ _ B). apply Z.pow_le_mono_r;lia.
Qed.
End Prec.
