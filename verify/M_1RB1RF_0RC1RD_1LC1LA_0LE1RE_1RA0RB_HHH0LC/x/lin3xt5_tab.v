From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3w08_pow lin3w11_mass lin3xg8_pow lin3ex6u_fast lin3ex6u_base lin3w54_wfast lin3xe5_num lin3xg2_dates lin3y01g_cap.
From L3 Require Import lin3w48_pow lin3w48_c_w11_tests lin3w48_c_w12_level lin3w48_fast lin3xt5_log lin3xt5_row.
Import ListNotations.
Local Open Scope Z_scope.
(* lin3xt5_tab: THE WHOLE TABLE OF ENTRIES IN LOGARITHMS.  From the logarithms of three fixed numbers of the machine (the bases of rows two and three and their partners; the same for every level)
   every row's brackets follow by additions: base' = (base * partner)^2, partner = 4 base - 3 (= 4 base up to one unit from row four on), weight' = 34 base^15 weight. *)
Definition atleast (s:Z) (f:fl) : Prop := 2^s<=fst f.   (* kept folded: lia would write the power out *)
Section Tab.
Variable p : Z.
Hypothesis p_low0 : 140<=p.
Hypothesis p_high : p<=1022.
Local Lemma p_low : 130<=p. Proof. lia. Qed.
Local Notation P := (2^p).
Local Notation Q := (2^(p-20)).
Local Notation E := (Er p).
Local Notation up := (up p).
Local Notation dn := (dn p).
Local Notation loss := (loss p).
Local Notation up_mul := (up_mul p p_low p_high).
Local Notation dn_mul := (dn_mul p p_low p_high).
Local Notation good := (good p).
Lemma up_mx f a : up f a -> up (mxU f) (a+P*2).
Proof.
 intros (F & A). pose proof (up_nn p p_low f a (conj F A)) as A0. pose proof (P_nn p p_low) as PN. destruct F as (F1 & F2).
 assert (V:pos (mxU f) /\ val (mxU f)<=4*val f).
 { unfold mxU,lin3w08_pow.muU,val,pos. destruct (Z.eqb_spec (snd f) 0) as [Z0|Z0];cbn [fst snd].
   - rewrite Z0,Z.max_r by lia. change (2^0) with 1. lia.
   - pose proof (Z.pow_nonneg 2 (snd f) ltac:(lia)). split;[lia|]. nia. }
 destruct V as (O & V). split;[exact O|]. pose proof (val_pos _ O). pose proof (val_pos f (conj F1 F2)) as VF.
 apply (Z.le_trans _ ((4*val f)^P)). { apply Z.pow_le_mono_l. lia. }
 rewrite Z.pow_mul_l,(Z.add_comm a),(Z.mul_comm P),Z.pow_add_r by lia. change 4 with (2^2). rewrite <-Z.pow_mul_r by lia.
 apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact A].
Qed.
Lemma dn_mu f b s : 1<=s -> atleast s f -> dn f b -> dn (muD f) (b+P*2-loss (s+1)).
Proof.
 intros S1' L ((F1 & F2) & B). unfold atleast in L. pose proof (P_nn p p_low) as PN.
 assert (N:0<2^s) by (apply Z.pow_pos_nonneg;lia). assert (VV:0<2^snd f) by (apply Z.pow_pos_nonneg;lia).
 assert (N2':2<=2^s) by (change 2 with (2^1) at 1;apply Z.pow_le_mono_r;lia).
 assert (EM:muD f=(4*fst f-3,snd f)). { unfold muD. rewrite (proj2 (Z.leb_le 3 (4*fst f))) by lia. reflexivity. }
 rewrite EM. assert (G:dn (4*fst f,snd f) (b+P*2)).
 { split;[split;cbn [fst snd];lia|]. unfold val in *. cbn [fst snd]. rewrite <-Z.mul_assoc,Z.pow_mul_l. change (4^P) with ((2^2)^P). rewrite <-Z.pow_mul_r by lia.
   apply (Z.le_trans _ (2^(2*P)*2^Z.max 0 b));[rewrite <-Z.pow_add_r by lia;apply Z.pow_le_mono_r;lia|]. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact B]. }
 refine (dn_ratio p p_low (s+1) _ _ _ ltac:(lia) G _ _);[split;cbn [fst snd];lia|]. replace (s+1-1) with s by lia. unfold val. cbn [fst snd].
 set (v:=2^snd f) in *. set (n:=2^s) in *. set (m:=fst f) in *. clearbody v n m.
 replace (4*m*v*(n-1)) with (v*(4*m*n-4*m)) by ring. replace ((4*m-3)*v*n) with (v*(4*m*n-3*n)) by ring. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Lemma dn_dec f b s : 1<=s -> atleast s f -> dn f b -> dn (decD f) (b-loss (s+1)).
Proof.
 intros S1' L D. unfold atleast in L. pose proof D as ((F1 & F2) & B).
 assert (N2':2<=2^s) by (change 2 with (2^1) at 1;apply Z.pow_le_mono_r;lia). assert (VV:0<2^snd f) by (apply Z.pow_pos_nonneg;lia).
 refine (dn_ratio p p_low (s+1) _ _ _ ltac:(lia) D _ _);[unfold decD;split;cbn [fst snd];lia|]. replace (s+1-1) with s by lia. unfold decD,val. cbn [fst snd]. rewrite Z.max_r by lia.
 set (v:=2^snd f) in *. set (n:=2^s) in *. set (m:=fst f) in *. clearbody v n m.
 replace (m*v*(n-1)) with (v*(m*n-m)) by ring. replace ((m-1)*v*n) with (v*(m*n-n)) by ring. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Lemma big_gen s f : 2<=s -> baseW=s+1 -> 0<=snd f -> atleast s f -> atleast s (nextD f).
Proof.
 unfold atleast. intros S2' EW F2 L. assert (T:2^baseW=2*2^s) by (rewrite EW,Z.pow_add_r by lia;change (2^1) with 2;lia).
 assert (N:4<=2^s) by (change 4 with (2^2);apply Z.pow_le_mono_r;lia).
 assert (O:pos f) by (split;lia).
 assert (OM:pos (muD f) /\ 2<=fst (muD f)). { unfold muD. rewrite (proj2 (Z.leb_le 3 (4*fst f))) by lia. unfold pos. cbn [fst snd]. lia. } destruct OM as (OM & TM).
 assert (W:2<=baseW) by lia.
 assert (K:forall g h,pos g -> pos h -> 2^s<=fst g -> 2<=fst h -> pos (mulD g h) /\ 2^s<=fst (mulD g h)).
 { intros g h G H LG LH. destruct (mulF_pos g h G H) as (O2 & _). destruct (dnW_shape baseW _ W O2) as (O3 & _ & _ & Z0). split;[exact O3|]. unfold mulD,mulDW. replace (baseW-1) with s in Z0 by lia. apply Z0.
   rewrite T. unfold mulF. cbn [fst snd]. clear - LG LH N. set (n:=2^s) in *. clearbody n. nia. }
 unfold nextD. cbv zeta. destruct (K f (muD f) O OM L TM) as (H1 & H2). exact (proj2 (K _ _ H1 H1 H2 ltac:(lia))).
Qed.
Lemma big_next f : 0<=snd f -> atleast 1023 f -> atleast 1023 (nextD f).
Proof. apply big_gen;[lia|reflexivity]. Qed.
Definition mk (j:nat) (X a m b n d ku kl:Z) : lent :=
 {| lMU:=m; lLU:=a; lMD:=n; lLD:=b; lKU:=ku; lKL:=kl; lTD:=b-d+P*(36+16*Z.of_nat j)-1+P*X-1; lTU:=a+P*(36+16*Z.of_nat j)+1+P*X+1 |}.
Lemma mk_good k X j a m b n d ku kl : 0<=X -> up (lxU (S j)) a -> up (mxU (lxU (S j))) m -> dn (lamD (S j)) b -> dn (muD (lamD (S j))) n -> dn (decD (lamD (S j))) (b-d) ->
 up (kU k j) ku -> dn (kL k j) kl -> good (direct k X j) (mk j X a m b n d ku kl).
Proof.
 intros X0 A M B N D KU KL. unfold lin3xt5_row.good,direct,entOf,mk. cbn [eMU eLU eMD eLD eKU eKL eTD eTU lMU lLU lMD lLD lKU lKL lTD lTU].
 pose proof (two_nn p p_low0 p_high X X0) as (XU & XD). pose proof (two_nn p p_low0 p_high (36+16*Z.of_nat j) ltac:(lia)) as (JU & JD).
 split;[exact M|]. split;[exact A|]. split;[exact N|]. split;[exact B|]. split;[exact KU|]. split;[exact KL|]. split.
 - exact (dn_mul _ _ _ _ (dn_mul _ _ _ _ D JD) XD).
 - exact (up_mul _ _ _ _ (up_mul _ _ _ _ A JU) XU).
Qed.
Definition kuN (a ku:Z) : Z := P*34+(15*a+E)+1+ku+1.
Definition klN (b kl:Z) : Z := c1022*Q+(15*b-E)-1+kl-1.
Definition aN (a m:Z) : Z := 2*(a+m+1)+1.
Definition bN (b n:Z) : Z := 2*(b+n-1)-1.
Lemma ku_ok k j a ku : up (lxU (S j)) a -> up (kU k j) ku -> up (kU k (S j)) (kuN a ku).
Proof.
 intros A K. pose proof p_low as PL. change (kU k (S j)) with (mulU (mulU (1,34) (powU (lxU (S j)) 15)) (kU k j)).
 refine (up_mul _ _ _ _ (up_mul _ _ _ _ (proj1 (two_nn p p_low0 p_high 34 ltac:(lia))) (up_pow p p_low p_high _ _ 15 _ A)) K). change (Z.log2 15) with 3. lia.
Qed.
Lemma kl_ok k j b kl : dn (lamD (S j)) b -> dn (kL k j) kl -> dn (kL k (S j)) (klN b kl).
Proof.
 intros A K. pose proof p_low as PL. change (kL k (S j)) with (mulD (mulD (1022,24) (powD (lamD (S j)) 15)) (kL k j)).
 refine (dn_mul _ _ _ _ (dn_mul _ _ _ _ (dn_small p p_low0 (1022,24) c1022 _ _) (dn_pow p p_low p_high _ _ 15 _ A)) K);[split;cbn [fst snd];lia|vm_compute;reflexivity|change (Z.log2 15) with 3;lia].
Qed.
Lemma a_ok j a m : up (lxU (S j)) a -> up (mxU (lxU (S j))) m -> up (lxU (S (S j))) (aN a m).
Proof.
 intros A M. change (lxU (S (S j))) with (let h:=mulU (lxU (S j)) (mxU (lxU (S j))) in mulU h h). cbv zeta. pose proof (up_mul _ _ _ _ A M) as H.
 refine (up_mono p p_low _ _ _ (up_mul _ _ _ _ H H) _). unfold aN. lia.
Qed.
Lemma b_ok j b n : dn (lamD (S j)) b -> dn (muD (lamD (S j))) n -> dn (lamD (S (S j))) (bN b n).
Proof.
 intros A M. change (lamD (S (S j))) with (let h:=mulD (lamD (S j)) (muD (lamD (S j))) in mulD h h). cbv zeta. pose proof (dn_mul _ _ _ _ A M) as H.
 refine (dn_mono p p_low _ _ _ (dn_mul _ _ _ _ H H) _). unfold bN. lia.
Qed.
Fixpoint tail (X:Z) (n j:nat) (a b ku kl:Z) : list lent := match n with O => nil
 | S n' => let m:=a+P*2 in let v:=b+P*2-1 in mk j X a m b v 1 ku kl::tail X n' (S j) (aN a m) (bN b v) (kuN a ku) (klN b kl) end.
Definition inv (k j:nat) (a b ku kl:Z) : Prop := up (lxU (S j)) a /\ dn (lamD (S j)) b /\ atleast 1023 (lamD (S j)) /\ up (kU k j) ku /\ dn (kL k j) kl.
Lemma loss1 : loss (1023+1)=1. Proof. apply loss_big;lia. Qed.
Lemma tail_good k X (X0:0<=X) n : forall j a b ku kl i l,inv k j a b ku kl -> nth_error (tail X n j a b ku kl) i=Some l -> good (direct k X (j+i)) l.
Proof.
 induction n as [|n IH];intros j a b ku kl i l (A & B & T & KU & KL) H;[destruct i;discriminate H|]. cbn [tail] in H. cbv zeta in H.
 pose proof (up_mx _ _ A) as M. pose proof (dn_mu _ _ 1023 ltac:(lia) T B) as N. pose proof (dn_dec _ _ 1023 ltac:(lia) T B) as D. rewrite loss1 in N,D.
 destruct i as [|i].
 - injection H as <-. rewrite Nat.add_0_r. exact (mk_good _ _ _ _ _ _ _ _ _ _ X0 A M B N D KU KL).
 - rewrite Nat.add_succ_r. refine (IH (S j) _ _ _ _ i l _ H). split;[exact (a_ok _ _ _ A M)|]. split;[exact (b_ok _ _ _ B N)|].
   split;[exact (big_next _ (proj2 (proj1 B)) T)|]. split;[exact (ku_ok _ _ _ _ A KU)|exact (kl_ok _ _ _ _ B KL)].
Qed.
Variables (a1 m1 b1 n1 m2 n2 : Z).
Definition a2 : Z := aN a1 m1.
Definition b2 : Z := bN b1 n1.
Definition ltab (k:nat) (X:Z) (n:nat) : list lent :=
 let ku0:=cU (kU k 0)*Q in let kl0:=cD (kL k 0)*Q in let ku1:=kuN a1 ku0 in let kl1:=klN b1 kl0 in
 mk 0 X a1 m1 b1 n1 (loss (147+1)) ku0 kl0::mk 1 X a2 m2 b2 n2 (loss (594+1)) ku1 kl1::tail X n 2 (aN a2 m2) (bN b2 n2) (kuN a2 ku1) (klN b2 kl1).
Definition posb (f:fl) : bool := (1<=?fst f) &&& (0<=?snd f).
Lemma posb_ok f : posb f=true -> pos f.
Proof. unfold posb. intro H. destruct (Z.leb_spec 1 (fst f)) as [A|A];[|discriminate]. apply Z.leb_le in H. exact (conj A H). Qed.
(* the three bases *)
Hypothesis A1 : up (lxU 1) a1.
Hypothesis M1 : up (mxU (lxU 1)) m1.
Hypothesis B1 : dn (lamD 1) b1.
Hypothesis N1 : dn (muD (lamD 1)) n1.
Hypothesis M2 : up (mxU (lxU 2)) m2.
Hypothesis N2 : dn (muD (lamD 2)) n2.
Hypothesis S1 : atleast 147 (lamD 1).
Hypothesis S2 : atleast 594 (lamD 2).
Hypothesis S3 : atleast 1023 (lamD 3).
Lemma nth_zero {A} (a:A) t l : nth_error (a::t) 0=Some l -> a=l. Proof. cbn. intro H. injection H as H. exact H. Qed.
Lemma nth_succ {A} (a:A) t i : nth_error (a::t) (S i)=nth_error t i. Proof. reflexivity. Qed.
Theorem ltab_good k X n j l : 0<=X -> pos (kU k 0) -> pos (kL k 0) -> nth_error (ltab k X n) j=Some l -> good (direct k X j) l.
Proof.
 intros X0 PU PL H. unfold ltab in H. cbv zeta in H.
 pose proof (up_small p p_low0 _ _ PU eq_refl) as KU0. pose proof (dn_small p p_low0 _ _ PL eq_refl) as KL0.
 pose proof (ku_ok k 0 _ _ A1 KU0) as KU1. pose proof (kl_ok k 0 _ _ B1 KL0) as KL1. pose proof (a_ok 0 _ _ A1 M1) as A2. pose proof (b_ok 0 _ _ B1 N1) as B2. fold a2 in A2. fold b2 in B2.
 destruct j as [|[|j]].
 - apply nth_zero in H. rewrite <-H. refine (mk_good _ _ _ _ _ _ _ _ _ _ X0 A1 M1 B1 N1 (dn_dec _ _ 147 ltac:(clear;lia) S1 B1) KU0 KL0).
 - rewrite nth_succ in H. apply nth_zero in H. rewrite <-H. refine (mk_good _ _ _ _ _ _ _ _ _ _ X0 A2 M2 B2 N2 (dn_dec _ _ 594 ltac:(clear;lia) S2 B2) KU1 KL1).
 - rewrite !nth_succ in H. refine (tail_good k X X0 n 2 _ _ _ _ j l _ H). split;[exact (a_ok 1 _ _ A2 M2)|]. split;[exact (b_ok 1 _ _ B2 N2)|]. split;[exact S3|].
   split;[exact (ku_ok k 1 _ _ A2 KU1)|exact (kl_ok k 1 _ _ B2 KL1)].
Qed.
(* the tests over the table *)
Definition at_ (lt:list lent) (j:nat) (f:lent->bool) : bool := match nth_error lt j with Some l => f l | None => false end.
Definition cutL (l:lent) (U M:Z) : bool := (9<=?U) &&& (U<?M) &&& safeL p l (U-1) &&& highL p l U (U/2) &&& highL p l U (U/2-2) &&& zeroL p l (M-1).
Definition rowL (k:nat) (U M:Z) (l:lent) : bool := (9<=?U) &&& (if U<?M then bigT k U &&& cutL l U M else (U=?M) &&& safeL p l (U-1)).
(* the same row with two long products instead of five: both dates times one logarithm, the rest are products by short or sparse numbers *)
Definition cutQ (l:lent) (U M:Z) : bool :=
 let PV:=P in let QV:=Q in let EV:=E in let P2:=PV*2 in let lu:=lLU l in let mz:=lin3xg8_pow.mulZ lu in let I:=U/2 in let J:=(U-1)/2 in
 (9<=?U) &&& (U<?M) &&& inU p (U-1) J &&& inU p U I &&& inU p U (I-2) &&& fits p (M-1) &&&
 (let a:=mz U in let dm:=lMU l-lu-P2 in let b:=a-(lu-lLD l)*U in let dn:=lMD l-lLD l-P2 in let lhs:=PV*4+lTU l+1 in
  (c4097*QV+((a-lu+(dm*J+P2*J)+2*EV+1)+lKU l+1)+1<=?PV*10+lTD l-1) &&& (lhs<=?(b+(dn*I+P2*I)-2*EV-1)+lKL l-1) &&& (lhs<=?(b+(dn*(I-2)+P2*(I-2))-2*EV-1)+lKL l-1) &&&
  (PV*12+(mz M-lu+EV+lKU l+1)+1<=?c4095*QV+lTD l-1)).
Definition rowQ (k:nat) (U M:Z) (l:lent) : bool := (9<=?U) &&& (if U<?M then bigT k U &&& cutQ l U M else (U=?M) &&& safeL p l (U-1)).
Definition upL (k:nat) (lt:list lent) (z:nat) (U4:Z) (us:list Z) : bool := (Z.of_nat k<=?1000000) &&& allE (fun i=>at_ lt (S (S (S i))) (rowQ k (List.nth i us 0) (markZ U4 us i))) (List.seq 0 z).
Definition oddRowL (k:nat) (l:lent) (U M:Z) : bool :=
 (U mod 2=?1) &&& (U+2<=?M) &&& (2*(16*Z.of_nat k+80)<=?U) &&& safeL p l (U-1) &&& over3L p l U (U/2) &&& underL p l U (U/2) &&& highL p l (U+1) ((U+1)/2) &&& highL p l (U+1) ((U+1)/2-2) &&& zeroL p l (M-1).
Definition evenRowL (k:nat) (l:lent) (U M:Z) : bool :=
 safeL p l (U-1) &&& over3L p l U (U/2) &&& underL p l U (U/2) &&& highL p l (U+1) ((U+1)/2) &&& highL p l (U+1) ((U+1)/2-2) &&& zeroL p l (M-1)
  &&& (U mod 4=?2) &&& (U+2<=?M) &&& (2*(16*Z.of_nat k+80)<=?U).
Definition cutLL (l:lent) (u mu:Z) : bool := (4<=?u) &&& highLL p l u (u/2) &&& (if highLL p l u (u/2-1) then true else highLL p l u (u/2-2)) &&& zeroLL p l mu.
Definition cutL2 (l:lent) (u mu:Z) : bool := (4<=?u) &&& highLL p l u (u/2) &&& highLL p l u (u/2-2) &&& zeroLL p l mu.
Lemma both (a b:bool) : a &&& b=true -> a=true /\ b=true. Proof. destruct a;[auto|discriminate]. Qed.
Ltac parts := repeat match goal with T:(?a &&& ?b)=true |- _ => apply both in T;let T1:=fresh "T" in let T2:=fresh "T" in destruct T as (T1 & T2) end.
Ltac put := repeat match goal with T:?x=true |- context[?x] => rewrite T end.
Lemma leb_to a b c d : (a<=?b)=true -> c<=a -> b<=d -> (c<=?d)=true. Proof. intros H A B. apply Z.leb_le in H. apply Z.leb_le. lia. Qed.
Lemma cutQ_ok l U M : cutQ l U M=true -> cutL l U M=true.
Proof.
 unfold cutQ. cbv zeta. rewrite !lin3xg8_pow.mulZ_ok. intro H. parts. unfold cutL,safeL,highL,zeroL,gUL,gDL. put.
 repeat match goal with T:(?a <=? ?b)=true |- context[?c <=? ?d] => rewrite (leb_to a b c d T) by (clear;ring_simplify;lia) end. reflexivity.
Qed.
Lemma rowQ_ok k U M l : rowQ k U M l=true -> rowL k U M l=true.
Proof. unfold rowQ,rowL. intro H. parts. put. destruct (U<?M);[|exact T0]. parts. put. apply cutQ_ok. assumption. Qed.
Section One.
Variables (e:ent) (l:lent) (X:Z).
Hypothesis G : good e l.
Hypothesis X0 : 0<=X.
Local Notation safe_l := (safe_l p p_low0 p_high e l G X X0).
Local Notation high_l := (high_l p p_low0 p_high e l G X X0).
Local Notation zero_l := (zero_l p p_low0 p_high e l G X X0).
Local Notation over3_l := (over3_l p p_low0 p_high e l G X X0).
Local Notation under_l := (under_l p p_low0 p_high e l G X X0).
Local Notation highL_l := (highL_l p p_low0 p_high e l G X X0).
Local Notation zeroL_l := (zeroL_l p p_low0 p_high e l G X X0).
Ltac conv := repeat match goal with
 | T:safeL _ _ _=true |- _ => apply safe_l in T | T:highL _ _ _ _=true |- _ => apply high_l in T | T:zeroL _ _ _=true |- _ => apply zero_l in T
 | T:over3L _ _ _ _=true |- _ => apply over3_l in T | T:underL _ _ _ _=true |- _ => apply under_l in T | T:highLL _ _ _ _=true |- _ => apply highL_l in T | T:zeroLL _ _ _=true |- _ => apply zeroL_l in T end.
Lemma cut_l U M : cutL l U M=true -> cutE e U M X=true.
Proof. unfold cutL,cutE. intro H. parts. conv. put. reflexivity. Qed.
Lemma oddRow_l k U M : oddRowL k l U M=true -> oddRowE k e U M X=true.
Proof. unfold oddRowL,oddRowE. intro H. parts. conv. put. reflexivity. Qed.
Lemma evenRow_l k U M : evenRowL k l U M=true -> lin3w54_wfast.evenRowE k e U M X=true.
Proof. unfold evenRowL,lin3w54_wfast.evenRowE. intro H. parts. conv. put. reflexivity. Qed.
Lemma cutLL_l u mu : cutLL l u mu=true -> lin3xe5_num.cutF1 X e u mu=true.
Proof.
 unfold cutLL,lin3xe5_num.cutF1. intro H. parts. destruct (highLL p l u (u/2-1)) eqn:C;conv;put;[reflexivity|].
 destruct (lin3ex6u_fast.highLE e u (u/2-1) X);reflexivity.
Qed.
Lemma cutL2_l u mu : cutL2 l u mu=true -> lin3ex6u_fast.cutF X e u mu=true.
Proof. unfold cutL2,lin3ex6u_fast.cutF. intro H. parts. conv. put. reflexivity. Qed.
End One.
Lemma at_ok k X n j f (X0:0<=X) : pos (kU k 0) -> pos (kL k 0) -> at_ (ltab k X n) j f=true -> exists l,good (direct k X j) l /\ f l=true.
Proof. intros A B H. unfold at_ in H. destruct (nth_error (ltab k X n) j) as [l|] eqn:N;[|discriminate H]. exists l. exact (conj (ltab_good k X n j l X0 A B N) H). Qed.
Lemma allE_imp f g l : (forall i,f i=true -> g i=true) -> allE f l=true -> allE g l=true.
Proof. intros H. induction l as [|i l IH];[auto|]. cbn [allE]. destruct (f i) eqn:F;[|discriminate]. rewrite (H i F). exact IH. Qed.
Lemma allZ_imp {A} (f g:A->bool) l : (forall i,f i=true -> g i=true) -> lin3y01g_cap.allZ f l=true -> lin3y01g_cap.allZ g l=true.
Proof. intros H. induction l as [|i l IH];[auto|]. cbn [lin3y01g_cap.allZ]. destruct (f i) eqn:F;[|discriminate]. rewrite (H i F). exact IH. Qed.
Definition okL (k:nat) (X:Z) : bool := (0<=?X) &&& posb (kU k 0) &&& posb (kL k 0).
Lemma okL_ok k X : okL k X=true -> 0<=X /\ pos (kU k 0) /\ pos (kL k 0).
Proof. unfold okL. intro H. destruct (Z.leb_spec 0 X) as [A|A];[|discriminate]. destruct (posb (kU k 0)) eqn:B;[|discriminate]. exact (conj A (conj (posb_ok _ B) (posb_ok _ H))). Qed.
Section Level.
Variables (k:nat) (X:Z).
Hypothesis O : okL k X=true.
Let X0 := proj1 (okL_ok k X O).
Let PU := proj1 (proj2 (okL_ok k X O)).
Let PL := proj2 (proj2 (okL_ok k X O)).
Lemma row_l n j U M : at_ (ltab k X n) j (rowL k U M)=true -> ((9<=?U) &&& (if U<?M then bigT k U &&& cutE (direct k X j) U M X else (U=?M) &&& safeE (direct k X j) (U-1) X))=true.
Proof.
 intro H. destruct (at_ok k X n _ _ X0 PU PL H) as (l & G & R). unfold rowL in R. parts. put. destruct (U<?M);parts.
 - match goal with T:cutL _ _ _=true |- _ => apply (cut_l _ _ _ G X0) in T end. put. reflexivity.
 - match goal with T:safeL _ _ _=true |- _ => apply (safe_l p p_low0 p_high _ _ G X X0) in T end. put. reflexivity.
Qed.
Lemma up_l n n' z U4 us : upL k (ltab k X n) z U4 us=true -> upF k X (table k X n') z U4 us=true.
Proof.
 unfold upL,upF. intro H. apply both in H. destruct H as (H1 & H). rewrite H1. revert H. apply allE_imp. intros i H.
 assert (R:at_ (ltab k X n) (S (S (S i))) (rowL k (List.nth i us 0) (markZ U4 us i))=true) by (revert H;unfold at_;destruct (nth_error (ltab k X n) (S (S (S i))));[apply rowQ_ok|discriminate]).
 clear H. rename R into H. apply row_l in H. unfold aboveE. cbv zeta. rewrite get_eq. exact H.
Qed.
Lemma cut_at n n' j U M : at_ (ltab k X n) j (fun l=>cutL l U M)=true -> cutE (getE k X (table k X n') j) U M X=true.
Proof. intro H. destruct (at_ok k X n _ _ X0 PU PL H) as (l & G & R). rewrite get_eq. exact (cut_l _ _ _ G X0 _ _ R). Qed.
Lemma cut_dir n j U M : at_ (ltab k X n) j (fun l=>cutL l U M)=true -> cutE (direct k X j) U M X=true.
Proof. intro H. destruct (at_ok k X n _ _ X0 PU PL H) as (l & G & R). exact (cut_l _ _ _ G X0 _ _ R). Qed.
End Level.
Definition levelL k z (X F U2 U3 U4:Z) us : bool := okL k X &&& (let lt:=ltab k X (S z) in
 bigT k U2 &&& at_ lt 0 (fun l=>cutL l U2 (F+1)) &&& bigT k U3 &&& at_ lt 1 (fun l=>cutL l U3 ((U2-9)/4)) &&& bigT k U4 &&& at_ lt 2 (fun l=>cutL l U4 ((U3-9)/4)) &&& upL k lt z U4 us).
Definition restL k z (X U2 U3 U4:Z) us : bool := okL k X &&& (let lt:=ltab k X (S z) in
 (9<=?U2) &&& bigT k U3 &&& at_ lt 1 (fun l=>cutL l U3 ((U2-9)/4)) &&& bigT k U4 &&& at_ lt 2 (fun l=>cutL l U4 ((U3-9)/4)) &&& upL k lt z U4 us).
Definition restUL k z (X U2 U3 U4:Z) us : bool := okL k X &&& (let lt:=ltab k X (S z) in
 (9<=?U2) &&& at_ lt 1 (fun l=>oddRowL k l U3 ((U2-9)/4)) &&& bigT k U4 &&& at_ lt 2 (fun l=>cutL l U4 ((U3-9)/4)) &&& upL k lt z U4 us).
Definition levelEL k z (X F U2 U3 U4:Z) us : bool := okL k X &&& (let lt:=ltab k X (S z) in
 bigT k U2 &&& at_ lt 0 (fun l=>cutL l U2 (F+1)) &&& at_ lt 1 (fun l=>evenRowL k l U3 ((U2-9)/4)) &&& bigT k U4 &&& at_ lt 2 (fun l=>cutL l U4 ((U3-9)/4)) &&& upL k lt z U4 us).
Ltac lev := let H:=fresh in intro H;apply both in H;let O:=fresh "O" in destruct H as (O & H);cbv zeta in H |- *;parts;
 match goal with |- context[table _ _ ?n'] =>
 repeat match goal with T:at_ _ _ (fun l=>cutL l _ _)=true |- _ => apply (cut_at _ _ O _ n') in T | T:upL _ _ _ _ _=true |- _ => apply (up_l _ _ O _ n') in T end end.
Lemma level_l k z X F U2 U3 U4 us : levelL k z X F U2 U3 U4 us=true -> levelF k z X F U2 U3 U4 us=true.
Proof. unfold levelL,levelF. lev. put. reflexivity. Qed.
Lemma rest_l k z X U2 U3 U4 us : restL k z X U2 U3 U4 us=true -> restF k z X U2 U3 U4 us=true.
Proof. unfold restL,restF. lev. put. reflexivity. Qed.
Lemma restU_l k z X U2 U3 U4 us : restUL k z X U2 U3 U4 us=true -> restUF k z X U2 U3 U4 us=true.
Proof.
 unfold restUL,restUF. lev. destruct (okL_ok k X O) as (X0 & PU & PL).
 match goal with T:at_ _ 1 _=true |- _ => destruct (at_ok k X _ _ _ X0 PU PL T) as (l & G & R) end. apply (oddRow_l _ _ _ G X0) in R. rewrite (get_eq k X _ 1). put. reflexivity.
Qed.
Lemma levelE_l k z X F U2 U3 U4 us : levelEL k z X F U2 U3 U4 us=true -> lin3w54_wfast.levelEF k z X F U2 U3 U4 us=true.
Proof.
 unfold levelEL,lin3w54_wfast.levelEF. lev. destruct (okL_ok k X O) as (X0 & PU & PL).
 match goal with T:at_ _ 1 _=true |- _ => destruct (at_ok k X _ _ _ X0 PU PL T) as (l & G & R) end. apply (evenRow_l _ _ _ G X0) in R. rewrite (get_eq k X _ 1). put. reflexivity.
Qed.
End Tab.
