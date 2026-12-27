(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e12_ret d40_to_r20_jumpc e12_to_e40_clsx e19_chain_to_chain e213_to_e220_choice e231_to_x06_open e232_to_e493_land
 e272_to_h69_last e27_to_e28_merge e482_to_e492_test e488_link_to_link e492_to_e500_up e495_to_e498_late e83_to_e89_tokj.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3xu7_ok.
(* Words with periodic digits.  If 15*E = -a + 4^ka*z with |a| small, the base-4 digits of E are periodic of period 2
   below ka, never two 3s in a row, and lowW E N is a legal word (okW) for every N the size bound allows.  Nothing is evaluated at the level. *)
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r14_win lin3r20_jumpc lin3e19_can lin3e213_train lin3e214_end lin3e481_mod lin3e488_res.
Lemma okb_of w : okW w -> okb w=true.
Proof.
 induction w as [|x v IH];intro H;[reflexivity|]. cbn [okW] in H. destruct H as [H1 H2]. cbn [okb]. rewrite (IH H1). cbn [andb].
 destruct x;try reflexivity;try (rewrite H2;reflexivity). apply N.leb_le. exact H2.
Qed.
Lemma okS_of w : okW w -> exists s,okS w=Some (LpN (length w),s) /\ valW w+s+1=LpN (length w).
Proof.
 induction w as [|x v IH];intro H;[exists 0;split;reflexivity|]. cbn [okW] in H. destruct H as [H1 H2]. destruct (IH H1) as (s & S1 & S2).
 pose proof (LpN_pos (length v)) as Lp. rewrite okS_cons,S1. unfold okS1. cbn [length valW]. rewrite LpN_S.
 destruct x;try (subst v;cbn [length LpN valW] in * );try (destruct (N.leb_spec 1 s) as [L|L];[|exfalso;lia]);
 (eexists;split;[reflexivity|]);cbn [offp length LpN] in *;lia.
Qed.
(* the last digit 0 written pDp instead of pD *)
Lemma okW_last w : NF w -> okW (w++[pD]) -> okW (w++[pDp]).
Proof.
 intros Hn. induction Hn as [|x w Hx Hn IH];intro H;[split;[exact I|reflexivity]|].
 cbn [app okW] in H |- *. destruct H as [H1 H2]. split;[exact (IH H1)|]. destruct x;cbn in Hx;try discriminate;try exact I.
 rewrite length_app in *. cbn [length] in *. pose proof (T_rel (w++[pD])) as T1. pose proof (T_rel (w++[pDp])) as T2.
 rewrite Tv_app,sD_app in T1,T2. cbn [Tv sD tdg dlt length] in T1,T2. lia.
Qed.
Lemma lowW_self w : NF w -> lowW (Tv w) (length w)=w.
Proof. intro H. exact (lowW_eq (length w) [] w H eq_refl). Qed.
Lemma digit_cut E k : E mod p4 (S k)=((E/p4 k) mod 4)*p4 k+E mod p4 k.
Proof. rewrite pow4_S,(N.mul_comm 4),N.Div0.mod_mul_r. rewrite (N.mul_comm (p4 k)). apply N.add_comm. Qed.
Definition fits (a:Z) (ka:nat) (E:N) : Prop := exists z,(15*Z.of_N E=-a+lin3e93_sweep.p4 ka*z)%Z.
Lemma p4ZN k : lin3e93_sweep.p4 k=Z.of_N (p4 k).
Proof. rewrite lin3e93_sweep.p4_eq,N2Z.inj_pow,nat_N_Z. reflexivity. Qed.
Lemma fits_low a ka k E : (k<=ka)%nat -> fits a ka E -> fits a k E.
Proof. intros L (z & H). exists (lin3e93_sweep.p4 (ka-k)*z)%Z. rewrite H. replace ka with (k+(ka-k))%nat at 1 by lia. rewrite p4plus. ring. Qed.
Lemma fits_mod a k E : fits a k E -> exists c,(15*Z.of_N (E mod p4 k)+a=c*Z.of_N (p4 k))%Z.
Proof.
 intros (z & H). rewrite p4ZN in H. pose proof (p4_pos k) as P. pose proof (N.div_mod E (p4 k) ltac:(lia)) as D.
 exists (z-15*Z.of_N (E/p4 k))%Z. set (r:=E mod p4 k) in *. set (q:=E/p4 k) in *. set (X:=p4 k) in *. clearbody r q X. subst E. rewrite N2Z.inj_add,N2Z.inj_mul in H. nia.
Qed.
(* never two 3s in a row *)
Lemma no_33 a ka k E : (S (S k)<=ka)%nat -> (Z.abs a<Z.of_N (p4 k))%Z -> (a<=0 \/ a mod 15<>0)%Z -> fits a ka E ->
 (E/p4 k) mod 4=3 -> (E/p4 (S k)) mod 4<>3.
Proof.
 intros L Ab Na F D0 D1. destruct (fits_mod _ _ _ (fits_low _ _ _ _ L F)) as (c & C).
 rewrite (digit_cut E (S k)),(digit_cut E k),D0,D1 in C. pose proof (N.mod_lt E (p4 k) ltac:(pose proof (p4_pos k);(clear - H;lia))) as B0.
 set (s:=E mod p4 k) in *. clearbody s. clear D0 D1 F. rewrite !pow4_S in C. set (X:=p4 k) in *. clearbody X.
 assert (C1:(16*c*Z.of_N X=225*Z.of_N X+15*Z.of_N s+a)%Z) by lia.
 assert (Hc:(c=15)%Z).
 { destruct (Z.lt_trichotomy c 15) as [Lc|[Ec|Gc]];[|exact Ec|];exfalso.
   - pose proof (Z.mul_le_mono_nonneg_r c 14 (Z.of_N X) ltac:(lia) ltac:(lia)). clear - Ab B0 C H;lia.
   - pose proof (Z.mul_le_mono_nonneg_r 16 c (Z.of_N X) ltac:(lia) ltac:(lia)). lia. }
 subst c. assert (A15:(a=15*(Z.of_N X-Z.of_N s))%Z) by lia.
 destruct Na as [Na|Na];[lia|]. apply Na. rewrite A15,Z.mul_comm. apply Z.mod_mul. lia.
Qed.
Lemma size4 k : (4<=k)%nat -> 4*N.of_nat (k+13)+7<=p4 k.
Proof. intro K. induction K as [|k K IH];[vm_compute;discriminate|]. rewrite pow4_S. lia. Qed.
Definition baseN (a:Z) (L:nat) : N := Z.to_N ((-adjust (S L)*(-a)) mod lin3e93_sweep.p4 (S L))%Z.
Definition famT (a:Z) (L:nat) : bool :=
 Nat.leb 4 L && (Z.abs a<?Z.of_N (p4 L))%Z && ((a<=?0)%Z || negb (a mod 15=?0)%Z) && negb ((baseN a L/p4 L) mod 4=?3) && okb (lowW (baseN a L) L).
Lemma base_is a L E : fits a (S L) E -> E mod p4 (S L)=baseN a L.
Proof. intros (z & H). unfold baseN. rewrite <-(residue15 _ _ _ _ H). rewrite p4ZN,<-N2Z.inj_mod,N2Z.id. reflexivity. Qed.
Section Family.
Variables (a:Z) (L ka:nat) (E:N).
Hypothesis T : famT a L=true.
Hypothesis K : (L+2<=ka)%nat.
Hypothesis F : fits a ka E.
Lemma fam_facts : (4<=L)%nat /\ (Z.abs a<Z.of_N (p4 L))%Z /\ (a<=0 \/ a mod 15<>0)%Z /\ (E/p4 L) mod 4<>3 /\ okW (lowW E L).
Proof.
 unfold famT in T. rewrite !andb_true_iff,orb_true_iff,!negb_true_iff in T. destruct T as ((((T1 & T2) & T3) & T4) & T5).
 apply Nat.leb_le in T1. apply Z.ltb_lt in T2. apply N.eqb_neq in T4. apply okb_ok in T5.
 assert (F1:fits a (S L) E) by (apply (fits_low a ka);[lia|exact F]). rewrite <-(base_is a L E F1) in T4,T5. rewrite <-lin3r20_jumpc.lowW_mod in T5.
 rewrite digit_cut,N.div_add_l in T4 by (pose proof (p4_pos L);(clear - H;lia)). rewrite (N.div_small (E mod p4 L)),N.add_0_r,N.Div0.mod_mod in T4 by (apply N.mod_lt;pose proof (p4_pos L);(clear - H;lia)).
 split;[exact T1|]. split;[exact T2|]. split;[|split;[exact T4|exact T5]].
 destruct T3 as [T3|T3];[left;apply Z.leb_le;exact T3|right;apply Z.eqb_neq;exact T3].
Qed.
Lemma climb k : (L<=k)%nat -> (S k<ka)%nat -> exists m,(m=k \/ S m=k)%nat /\ (L<=m)%nat /\ (E/p4 m) mod 4<>3 /\ okW (lowW E m).
Proof.
 destruct fam_facts as (L4 & Ab & Na & D & O). induction 1 as [|k Lk IH];intro B;[exists L;repeat split;[left;reflexivity|constructor|exact D|exact O]|].
 destruct (IH ltac:(lia)) as (m & M & Lm & Dm & Om).
 assert (W:forall N,(m<=N)%nat -> (N<=m+13)%nat -> okW (lowW E N)).
 { intros N N1 N2. apply (okW_low E N m ltac:((clear - D Dm L4 Lk Lm; lia)) N1 Dm Om). pose proof (size4 m ltac:((clear - D L4 Lm; lia))). (clear - D Dm H N2; lia). }
 destruct (N.eq_dec ((E/p4 (S k)) mod 4) 3) as [D3|D3].
 - exists k. split;[right;reflexivity|]. split;[exact Lk|]. split;[|apply W;clear - M Lk;lia].
   intro D0. refine (no_33 a ka k E ltac:(clear - B;lia) _ Na F D0 D3). apply (Z.lt_le_trans _ _ _ Ab). pose proof (N.pow_le_mono_r 4 (N.of_nat L) (N.of_nat k) ltac:((clear; lia)) ltac:((clear - Lk; lia))). clear - H;lia.
 - exists (S k). split;[left;reflexivity|]. split;[(clear - Lk;lia)|]. split;[exact D3|apply W;clear - M Lk;lia].
Qed.
Theorem fam_ok N : (ka<=N<=ka+10)%nat -> okW (lowW E N).
Proof.
 intro B. destruct fam_facts as (L4 & _). destruct (climb (ka-2) ltac:(lia) ltac:(lia)) as (m & M & Lm & Dm & Om).
 apply (okW_low E N m ltac:(lia) ltac:(lia) Dm Om). pose proof (size4 m ltac:(lia)). lia.
Qed.
End Family.
End lin3xu7_ok.

Module lin3xu7_next.
(* the four sweep tests of the line's opening, next_test_at ka i j 6, for every level ka >= L+2.
   The residue tested is exactly t = (1600*4^ka + 275 + 87*K)/15, K a constant of the pair (i,j): no wrap round 4^(ka+7), no rounding. *)
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r14_win lin3r20_jumpc lin3e19_head lin3e19_can lin3e28_cert lin3e482_checkwin lin3e492_quick
 lin3e492_cycle lin3xu7_ok.
Lemma Tv_small e j : e<p4 (S j) -> e mod 4=0 -> Tv (lowW e j)=e.
Proof. intros B E. pose proof (Tv_lowW e j) as T. rewrite E,N.add_0_r,(N.mod_small _ _ B) in T. exact T. Qed.
Lemma win_ok e j n M : p4 (S j)=M -> e mod 4=0 -> okW (lowW e j) -> e+n+7<=M ->
 (okb (lowW e j) && (Tv (lowW e j)+n+7<=?M))=true.
Proof. intros <- E O Sz. assert (B:e<p4 (S j)) by lia. rewrite (Tv_small e j B E),(okb_of _ O). apply N.leb_le. exact Sz. Qed.
(* the word of w3B: the recoding rpu of e is the word of 4^(j+1)-2e-2, its last digit written pDp *)
Lemma w3_ok e j n : (e+2)*4<=p4 j*4 -> e mod 16=12 -> (2<=j)%nat -> okW (lowW (p4 (S j)-2*e-8) j) -> n+3<=2*e+2 -> w3B n (lowW e j)=true.
Proof.
 intros B E J O Sz. destruct j as [|[|m]];[(clear - J;lia)|(clear - J;lia)|]. set (P:=p4 (S (S m))) in *.
 assert (EP:p4 (S (S (S m)))=4*P) by apply pow4_S. rewrite EP in O.
 assert (P16:16<=P). { unfold P. rewrite !pow4_S. pose proof (p4_pos m). lia. }
 rewrite lowW_S. assert (D0:e/4^N.of_nat (S (S m))=0) by (apply N.div_small;fold P;lia). rewrite D0. change (pairOf (0 mod 4)) with pD.
 unfold w3B. change (plo pD) with 1%nat. set (v:=lowW e (S m)). assert (Hv:NF v) by apply NF_lowW. assert (Lv:length v=S m) by apply lowW_length.
 assert (E4:e mod 4=0) by lia.
 assert (Tv0:Tv v=e) by (apply Tv_small;[fold P;(clear - B E J P;lia)|exact E4]).
 pose proof (Tv_rp v 1 Hv ltac:(clear;lia)) as R. rewrite rpf_split in R. rewrite Tv0,Lv in R. fold P in R.
 assert (Lb:lastb 1 v=0%nat).
 { unfold v. clear - E. revert E. generalize 1%nat as b. revert e. induction m as [|m IH];intros e b E.
   - cbn [lowW lastb]. change (4^N.of_nat 1) with 4. replace ((e/4) mod 4) with 3;[reflexivity|].
     pose proof (N.div_mod e 16 ltac:(lia)) as D. rewrite E in D. rewrite D. replace (16*(e/16)+12) with ((4*(e/16)+3)*4) by (clear;lia). rewrite N.div_mul by lia. rewrite N.add_comm,(N.mul_comm 4),N.Div0.mod_add. reflexivity.
   - rewrite lowW_S. cbn [lastb]. apply IH. exact E. }
 rewrite Lb in R. change (f0 0) with pC in R. rewrite Tv_app in R. cbn [Tv tdg length] in R. change (4^N.of_nat 1) with 4 in R.
 set (w:=rpu 1 v) in *. assert (Lw:length w=S m) by (unfold w;rewrite rpu_length;exact Lv).
 assert (Nw:NF w) by (unfold w;apply NF_rpu).
 assert (T1:Tv (w++[pD])=4*P-2*e-8) by (rewrite Tv_app;cbn [Tv tdg length];(clear - B E E4 J P P16 R w;lia)).
 assert (T2:Tv (w++[pDp])=4*P-2*e-8) by (rewrite Tv_app in *;exact T1).
 assert (W:lowW (4*P-2*e-8) (S (S m))=w++[pD]).
 { rewrite <-T1. replace (S (S m)) with (length (w++[pD])) by (rewrite length_app,Lw;cbn [length];(clear;lia)). apply lowW_self. apply NF_app. split;[exact Nw|repeat constructor]. }
 rewrite W in O. rewrite (okb_of _ (okW_last w Nw O)),T2,length_app,Lw. cbn [length andb]. replace (S m+1)%nat with (S (S m)) by (clear;lia).
 rewrite EP. apply N.leb_le. clear - B E J P P16 Sz;lia.
Qed.
Lemma u_three ka : exists v,p4 ka=3*v+1.
Proof. induction ka as [|k [v IH]];[exists 0;reflexivity|]. exists (4*v+1). rewrite pow4_S. lia. Qed.
Lemma u_big ka : (4<=ka)%nat -> exists v,p4 ka=256*v.
Proof. intro H. exists (p4 (ka-4)). change 256 with (p4 4). rewrite <-p4_add. f_equal. f_equal. lia. Qed.
Lemma lin_u ka : (6<=ka)%nat -> 100*N.of_nat ka+100<=p4 ka.
Proof. intro H. induction H as [|k H IH];[vm_compute;discriminate|]. rewrite pow4_S. lia. Qed.
Definition partA (K:Z) : Z := (275+87*K)%Z.
Definition nextT (K:Z) (L:nat) : bool :=
 (0<=?K)%Z && (K mod 16384=?0)%Z && (partA K mod 15=?5)%Z && Nat.leb 6 L &&
 famT (2*partA K+30) L && famT (8*partA K) L && famT (-(partA K+45)) L && famT (2*partA K+90) L.
Section Next.
Variables (ka i j L:nat) (K:Z).
Hypothesis T : nextT K L=true.
Hypothesis Ka : (L+2<=ka)%nat.
Hypothesis Y : (1021*1025*lin3e83_law.Yq ka i j=K*(87+30*lin3e93_sweep.p4 ka))%Z.
Theorem next_all : next_test_at ka i j 6=true.
Proof.
 unfold nextT in T. rewrite !andb_true_iff in T. destruct T as (((((((T1 & T2) & T3) & T4) & F1) & F2) & F3) & F4). clear T.
 apply Z.leb_le in T1. apply Z.eqb_eq in T2,T3. apply Nat.leb_le in T4.
 set (A:=partA K) in *. set (U:=p4 ka). destruct (u_three ka) as (v & Uv). destruct (u_big ka ltac:(lia)) as (x & Ux). pose proof (lin_u ka ltac:(lia)) as Lu. fold U in Uv,Ux,Lu.
 assert (A0:(275<=A)%Z) by (unfold A,partA;lia).
 assert (As:(8*A<Z.of_N U)%Z).
 { unfold famT in F2. rewrite !andb_true_iff in F2. destruct F2 as ((((_ & Ab) & _) & _) & _). apply Z.ltb_lt in Ab.
   pose proof (N.pow_le_mono_r 4 (N.of_nat L) (N.of_nat ka) ltac:(clear;lia) ltac:(clear - Ka;lia)). unfold U. lia. }
 assert (M:p4 (S (ka+6))=16384*U). { replace (S (ka+6)) with (7+ka)%nat by (clear;lia). rewrite p4_add. reflexivity. }
 assert (exists t,(15*Z.of_N t=1600*Z.of_N U+A)%Z) as (t & Ht).
 { exists (Z.to_N (320*Z.of_N v+(1600+A)/15)). pose proof (Z.div_mod (1600+A) 15 ltac:(lia)) as D. rewrite Z.add_mod,T3 in D by (clear;lia). change ((1600 mod 15+5) mod 15)%Z with 0%Z in D.
   rewrite Z2N.id by lia. lia. }
 pose proof (Z.div_mod K 16384 ltac:(lia)) as DK. rewrite T2,Z.add_0_r in DK. set (k:=(K/16384)%Z) in *. clearbody k.
 assert (Et:cycle_res ka i j (S (ka+6))=Z.of_N t).
 { unfold cycle_res. replace (1021*1025*lin3e83_law.Yq ka i j)%Z with (K*(87+30*lin3e93_sweep.p4 ka))%Z by (rewrite <-Y;ring).
   rewrite <-(lin3e488_res.residue15 _ (Z.of_N t) _ (-30*k)).
   - rewrite p4ZN,M. apply Z.mod_small. lia.
   - rewrite Ht,!p4ZN,M. fold U. unfold A,partA. rewrite DK. lia. }
 assert (Nn:Z.to_N (92*((lin3e93_sweep.p4 ka-1)/3)+24)=92*v+24).
 { rewrite p4ZN. fold U. rewrite Uv. replace (Z.of_N (3*v+1)-1)%Z with (Z.of_N v*3)%Z by lia. rewrite Z.div_mul by lia. lia. }
 assert (T256:t mod 256=189).
 { assert (KA:exists z,A=(256*z+19)%Z) by (exists (87*64*k+1)%Z;unfold A,partA;rewrite DK;ring). destruct KA as (z & Az).
   apply N2Z.inj. rewrite N2Z.inj_mod. symmetry. apply (Z.mod_unique _ _ (Z.of_N t/256)%Z);[left;lia|]. pose proof (Z.div_mod (Z.of_N t) 256 ltac:(lia)). pose proof (Z.mod_pos_bound (Z.of_N t) 256 ltac:(lia)). lia. }
 unfold next_test_at. rewrite Nn,Et,N2Z.id. unfold wquick. rewrite !M. cbv zeta.
 assert (tU:15*t<1601*U) by lia. assert (tL:1600*U<=15*t) by lia.
 pose proof (N.div_mod t 256 ltac:(clear;lia)) as Dt. rewrite T256 in Dt. set (h:=t/256) in *. clearbody h.
 rewrite (N.mod_small (2*t+2)) by lia. rewrite (N.mod_small (16384*U-(2*t+2))) by (clear - Dt Uv tL tU; lia).
 replace ((4*(16384*U-(2*t+2))+8) mod (16384*U)) with (16384*U-8*t).
 2:{ replace (4*(16384*U-(2*t+2))+8) with (16384*U-8*t+3*(16384*U)) by (clear - Dt Uv tL tU; lia). rewrite N.Div0.mod_add. symmetry. apply N.mod_small. (clear - Dt Uv tL tU; lia). }
 rewrite (N.mod_small (t+3)) by (clear - A As DK Dt Ht Ka Lu Nn T2 T256 T3 T4 U Uv Ux;lia).
 replace (t mod 4) with 1 by (rewrite Dt;replace (256*h+189) with (1+(64*h+47)*4) by (clear;lia);rewrite N.Div0.mod_add;reflexivity). change (1=?3) with false. cbv iota.
 rewrite T256. change (189=?189) with true.
 assert (O1:okW (lowW (16384*U-(2*t+2)) (ka+6))).
 { apply (fam_ok (2*A+30) L ka);[exact F1|exact Ka|exists (15*16384-3200)%Z;rewrite p4ZN;fold U;(clear - Ht Uv tU tL; lia)|(clear; lia)]. }
 assert (O2:okW (lowW (16384*U-8*t) (ka+6))).
 { apply (fam_ok (8*A) L ka);[exact F2|exact Ka|exists (15*16384-12800)%Z;rewrite p4ZN;fold U;(clear - Ht Uv tU tL; lia)|(clear; lia)]. }
 assert (O3:okW (lowW (t+3) (ka+6))).
 { apply (fam_ok (-(A+45)) L ka);[exact F3|exact Ka|exists 1600%Z;rewrite p4ZN;fold U;(clear - A DK Dt Ht Nn T2 T256 T3 U Uv Ux;lia)|(clear;lia)]. }
 assert (O4:okW (lowW (p4 (S (ka+6))-2*(t-1)-8) (ka+6))).
 { rewrite M. apply (fam_ok (2*A+90) L ka);[exact F4|exact Ka|exists (15*16384-3200)%Z;rewrite p4ZN;fold U;(clear - Ht Uv tU tL; lia)|(clear; lia)]. }
 assert (M4:forall q r,r mod 4=0 -> (4*q+r) mod 4=0) by (intros q r H;rewrite N.add_comm,N.mul_comm,N.Div0.mod_add;exact H).
 rewrite (win_ok (16384*U-(2*t+2)) (ka+6) (4*(92*v+24)) _ M);[| |exact O1|(clear - Dt Uv tL tU; lia)].
 2:{ replace (16384*U-(2*t+2)) with (4*(4096*U-128*h-95)+0) by (clear - Dt Uv tL tU; lia). apply M4. reflexivity. }
 rewrite (win_ok (16384*U-8*t) (ka+6) (8*(92*v+24)) _ M);[| |exact O2|(clear - Dt Uv tL tU; lia)].
 2:{ replace (16384*U-8*t) with (4*(4096*U-2*t)+0) by (clear - Dt Uv tL tU; lia). apply M4. reflexivity. }
 rewrite (win_ok (t+3) (ka+6) (4*(92*v+24)) _ M);[| |exact O3|(clear - A As DK Dt Ht Ka Lu Nn T2 T256 T3 T4 U Uv Ux;lia)].
 2:{ replace (t+3) with (4*(64*h+48)+0) by (clear - A DK Dt Ht Nn T2 T256 T3 U Uv Ux;lia). apply M4. reflexivity. }
 rewrite (w3_ok (t-1) (ka+6) (4*(92*v+24))).
 2:{ replace (ka+6)%nat with (6+ka)%nat by (clear;lia). rewrite p4_add. fold U. change (p4 6) with 4096. (clear - Dt Uv tL tU; lia). }
 2:{ rewrite Dt. replace (256*h+189-1) with (12+(16*h+11)*16) by (clear - Dt Uv tL tU; lia). rewrite N.Div0.mod_add. reflexivity. }
 2:(clear;lia). 2:exact O4. 2:(clear - Dt Uv tL tU; lia).
 assert (P4:p4 (ka+4)=256*U) by (rewrite Nat.add_comm,p4_add;reflexivity). rewrite P4.
 repeat (apply andb_true_iff;split);try reflexivity;try (apply Nat.leb_le;(clear; lia));apply N.leb_le;(first [clear - A A0 As DK Dt Ht Lu Nn T2 T256 T3 U Uv Ux tL; lia | clear - A A0 As DK Dt Ht Lu Nn T2 T256 T3 U Uv Ux; lia | clear - A As DK Dt Ht Nn T2 T256 T3 U Uv Ux tL; lia | lia]).
Qed.
End Next.
End lin3xu7_next.

Module lin3xu7_high.
(* the landing and merging test of the line's opening, high_test ka 9 0 (ka+9), for every level ka >= L+2.
   With s = (5960*4^ka + G)/15 the residue is 4^(ka+10) - s; the landing word is s - 184*4^ka + 35, the merging word 4*s - 736*4^ka + 144. *)
Import lin3k_phi lin3b1_jump lin3e0_fastphi lin3s7_blk lin3r14_win lin3r20_jumpc lin3e9_inv lin3e12_unit2 lin3e12_inv2 lin3e19_can lin3e28_cert
 lin3e495_res lin3e498_short lin3xu7_ok lin3xu7_next.
Lemma tail3_app u : tail3 (u++[pB;pD;pD])=Some u.
Proof. unfold tail3. rewrite rev_app_distr. cbn [rev app]. rewrite rev_involutive. reflexivity. Qed.
Lemma slack_of w n : okW w -> Tv w+sD w+3*n+4<=p4 (S (length w)) -> exists l s,okS w=Some (l,s) /\ (n<=?s)=true.
Proof.
 intros O B. destruct (okS_of w O) as (s & S1 & S2). exists (LpN (length w)),s. split;[exact S1|]. apply N.leb_le.
 pose proof (T_rel w) as R. pose proof (LpN_q (length w)) as Q. lia.
Qed.
Definition highC : Z := (273537564925*1479*2^30)%Z.
Definition highG : Z := (115+87*highC)%Z.
Definition highT (L:nat) : bool :=
 Nat.leb 6 L && famT (-(highG+525)) L && famT (-(4*highG+660)) L && famT (-(4*highG+2160)) L && famT (-(16*highG+8640)) L.
Section High.
Variables (ka L:nat).
Hypothesis T : highT L=true.
Hypothesis Ka : (L+2<=ka)%nat.
Let U := p4 ka.
Lemma Yq9 : lin3e83_law.Yq ka 9 (2+0)=(1479*2^30*(87+30*Z.of_N U))%Z.
Proof.
 unfold lin3e83_law.Yq,lin3e83_law.cqK,lin3e83_law.uK. rewrite lin3e83_law.p2_pow. rewrite <-lin3e93_sweep.p4_eq,p4ZN. fold U.
 change (Z.of_nat (2+0-2)) with 0%Z. change (4*Z.of_nat 9-6-8*0)%Z with 30%Z. ring.
Qed.
Lemma u_facts : exists v x,U=3*v+1 /\ U=256*x /\ 100*N.of_nat ka+100<=U /\ (16*highG+8640<Z.of_N U)%Z.
Proof.
 unfold highT in T. rewrite !andb_true_iff in T. destruct T as ((((T0 & _) & _) & _) & F). apply Nat.leb_le in T0.
 destruct (u_three ka) as (v & V). destruct (u_big ka ltac:(lia)) as (x & X). exists v,x. split;[exact V|]. split;[exact X|]. split;[apply lin_u;lia|].
 unfold famT in F. rewrite !andb_true_iff in F. destruct F as ((((_ & Ab) & _) & _) & _). apply Z.ltb_lt in Ab.
 pose proof (N.pow_le_mono_r 4 (N.of_nat L) (N.of_nat ka) ltac:(lia) ltac:(lia)). unfold U. lia.
Qed.
Lemma s_ex : exists s,(15*Z.of_N s=5960*Z.of_N U+highG)%Z.
Proof.
 destruct u_facts as (v & x & V & _). exists (Z.to_N (1192*Z.of_N v+(5960+highG)/15)).
 assert (D:((5960+highG)=15*((5960+highG)/15))%Z) by (vm_compute;reflexivity).
 assert (P:(0<=(5960+highG)/15)%Z) by (vm_compute;discriminate). rewrite Z2N.id by lia. lia.
Qed.
Lemma res_is s w : (15*Z.of_N s=5960*Z.of_N U+highG)%Z -> (w<=ka+15)%nat -> upper_res ka 9 0 w=((-Z.of_N s) mod Z.of_N (p4 w))%Z.
Proof.
 intros E W. unfold upper_res. rewrite Yq9,!p4ZN. fold U.
 assert (exists q,(2^30*Z.of_N U=Z.of_N (p4 w)*q)%Z) as (q & Q).
 { exists (Z.of_N (p4 (ka+15-w))). change (2^30)%Z with (Z.of_N (p4 15)). unfold U. rewrite <-!N2Z.inj_mul,<-!p4_add. do 3 f_equal. lia. }
 rewrite <-p4ZN. rewrite (lin3e488_res.residue15 w (-Z.of_N s)%Z (-(5960*Z.of_N U+115+273537564925*(1479*2^30*(87+30*Z.of_N U))))%Z (273537564925*1479*30*q)%Z).
 - f_equal. ring.
 - rewrite p4ZN. unfold highG,highC in E.
   replace (Z.of_N (p4 w)*(273537564925*1479*30*q))%Z with (273537564925*1479*30*(Z.of_N (p4 w)*q))%Z by ring. rewrite <-Q. lia.
Qed.
Theorem high_three : upper_res ka 9 0 1=3%Z.
Proof.
 destruct s_ex as (s & Hs). destruct u_facts as (v & x & V & X & _). rewrite (res_is s 1 Hs ltac:(lia)). change (Z.of_N (p4 1)) with 4%Z.
 assert (G:highG=(4*(highG/4)+3)%Z) by (vm_compute;reflexivity). symmetry.
 pose proof (Z.div_mod (-Z.of_N s) 4 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (-Z.of_N s) 4 ltac:(clear;lia)) as B.
 set (g:=(highG/4)%Z) in *. clearbody g. lia.
Qed.
Theorem high_all : high_test ka 9 0 (ka+9)=(true,true).
Proof.
 destruct s_ex as (s & Hs). destruct u_facts as (v & x & V & X & Lu & Gu).
 pose proof T as T'. unfold highT in T'. rewrite !andb_true_iff in T'. destruct T' as ((((T0 & F1) & F2) & F3) & F4). apply Nat.leb_le in T0.
 assert (Gm:highG=(256*(highG/256)+115)%Z) by (vm_compute;reflexivity). assert (Gp:(0<=highG)%Z) by (vm_compute;discriminate).
 assert (S256:exists h,s=256*h+93).
 { exists (s/256). pose proof (N.div_mod s 256 ltac:(lia)) as D. pose proof (N.mod_lt s 256 ltac:(clear;lia)). set (g:=(highG/256)%Z) in *. clearbody g. lia. }
 destruct S256 as (h & Sh). assert (Su:s<=399*U) by lia. assert (Sl:397*U<=s) by lia.
 assert (M1:p4 (S (ka+9))=1048576*U). { replace (S (ka+9)) with (10+ka)%nat by lia. rewrite p4_add. reflexivity. }
 assert (M2:p4 (S (S (ka+9)))=4194304*U) by (rewrite pow4_S,M1;lia).
 pose proof (res_is s (S (ka+9)) Hs ltac:(lia)) as Rc. set (G:=highG) in *. clearbody G. clear Gm.
 assert (Pz:high_size ka=Z.of_N (184*v+48)).
 { unfold high_size. rewrite p4ZN. fold U. rewrite V. replace (Z.of_N (3*v+1)-1)%Z with (Z.of_N v*3)%Z by lia. rewrite Z.div_mul by lia. lia. }
 assert (C:upper_res ka 9 0 (S (ka+9))=Z.of_N (1048576*U-s)).
 { rewrite Rc,M1. symmetry. apply (Z.mod_unique _ _ (-1)%Z);[left;(clear - Gp Gu Hs Sh Su U X; lia)|(clear - Gp Gu Hs Sh Su U X; lia)]. }
 unfold high_test. rewrite Pz,C,N2Z.id. f_equal.
 - set (y:=s+35-184*U). assert (Yb:y+184*U=s+35) by (clear - Sl;lia). clearbody y. assert (Hy:(15*Z.of_N y=3200*Z.of_N U+G+525)%Z) by (clear - Yb Hs Gp Gu;lia).
   assert (Y128:y mod 256=128). { replace y with (128+(h-184*x)*256) by (clear - C Gp Hs M1 Rc Sh Su U V X Yb;lia). rewrite N.Div0.mod_add. reflexivity. }
   assert (C4:(Z.of_N (1048576*U-s) mod 4=3)%Z).
   { symmetry. apply (Z.mod_unique _ _ (Z.of_N (262144*U-64*h-24))%Z);[left;(clear; lia)|(clear - C Sh Su U; lia)]. }
   assert (Ey:Z.to_N ((-12-3*Z.of_N (184*v+48)+4-(Z.of_N (1048576*U-s)-Z.of_N (1048576*U-s) mod 4)) mod mZ (ka+9))=y).
   { rewrite C4. unfold mZ. replace (4^Z.of_nat (S (ka+9)))%Z with (Z.of_N (1048576*U)) by (rewrite <-M1,N2Z.inj_pow,nat_N_Z;reflexivity).
     rewrite <-(N2Z.id y). f_equal. symmetry. apply (Z.mod_unique _ _ (-1)%Z);[left;(clear - C Hs Hy M1 Rc U Y128; lia)|(clear - C M1 Rc U V Y128 Yb; lia)]. }
   unfold land_number. rewrite Ey,C4. change (3=?3)%Z with true.
   assert (Y4:y mod 4=0). { pose proof (N.div_mod y 256 ltac:(clear;lia)) as D. rewrite Y128 in D. rewrite D. replace (256*(y/256)+128) with ((64*(y/256)+32)*4) by (clear;lia). apply N.Div0.mod_mul. }
   rewrite Y4. change (0=?0) with true.
   assert (Lw:exists u,lowW y (ka+9)=u++[pB;pD;pD] /\ NF u /\ length u=(ka+6)%nat).
   { destruct (lowW_hi (ka+6) 3 y) as (u & Eu). replace (ka+6+3)%nat with (ka+9)%nat in Eu by (clear;lia).
     assert (E3:lowW y 3=[pB;pD;pD]) by (rewrite lin3r20_jumpc.lowW_mod;change (4^N.of_nat 4) with 256;rewrite Y128;reflexivity). rewrite E3 in Eu.
     exists u. split;[exact Eu|]. pose proof (NF_lowW y (ka+9)) as Nl. rewrite Eu in Nl. split;[exact (proj1 (proj1 (NF_app _ _) Nl))|].
     pose proof (lowW_length y (ka+9)) as Ln. rewrite Eu,length_app in Ln. cbn [length] in Ln. clear - Ln. lia. }
   destruct Lw as (u & Eu & Nu & Lu').
   assert (Ty:Tv (u++[pB;pD;pD])=y) by (rewrite <-Eu;apply Tv_small;[rewrite M1;clear - Yb Su Lu;lia|exact Y4]).
   assert (Bu:sD u<=4*N.of_nat (ka+6)) by (rewrite <-Lu';apply (sD_NF_bnd u Nu)).
   rewrite Eu,tail3_app.
   assert (O1:okW (wIn u)).
   { unfold wIn. replace (u++[pB;pD;pDp]) with ((u++[pB;pD])++[pDp]) by (rewrite <-app_assoc;reflexivity). apply okW_last.
     - apply NF_app. split;[exact Nu|repeat constructor].
     - rewrite <-app_assoc. cbn [app]. rewrite <-Eu. apply (fam_ok (-(G+525)) L ka);[exact F1|exact Ka|exists 3200%Z;rewrite p4ZN;fold U;clear - Hy;lia|clear;lia]. }
   assert (To:Tv (u++[pC;pB;pB;pD])=4*y-96).
   { rewrite Tv_app in *. cbn [length Tv tdg] in *. change (4^N.of_nat 4) with 256. change (4^N.of_nat 3) with 64 in *. change (4^N.of_nat 2) with 16 in *. change (4^N.of_nat 1) with 4 in *. clear - Ty. lia. }
   assert (O2:okW (wOut u)).
   { unfold wOut. replace (u++[pC;pB;pB;pDp]) with ((u++[pC;pB;pB])++[pDp]) by (rewrite <-app_assoc;reflexivity). apply okW_last.
     - apply NF_app. split;[exact Nu|repeat constructor].
     - rewrite <-app_assoc. cbn [app]. rewrite <-(lowW_self (u++[pC;pB;pB;pD])) by (apply NF_app;split;[exact Nu|repeat constructor]).
       rewrite To,length_app,Lu'. cbn [length]. apply (fam_ok (-(4*G+660)) L ka);[exact F2|exact Ka|exists 12800%Z;rewrite p4ZN;fold U;clear - Hy Yb Sl;lia|clear;lia]. }
   destruct (slack_of (wIn u) (184*v+48-N.of_nat (ka+9)) O1) as (l1 & s1 & E1 & B1).
   { rewrite Tv_wIn. unfold wNF. rewrite Ty. unfold wIn. rewrite sD_app,length_app,Lu'. cbn [sD dlt length]. replace (S (ka+6+3)) with (S (ka+9)) by (clear;lia). rewrite M1. pose proof (N.le_sub_l (184*v+48) (N.of_nat (ka+9))) as Q. set (n:=184*v+48-N.of_nat (ka+9)) in *. clearbody n. clear - Yb Su Bu V Lu Q. lia. }
   destruct (slack_of (wOut u) (184*v+48-N.of_nat (ka+9)) O2) as (l2 & s2 & E2 & B2).
   { assert (Td:Tv (wOut u)=4*y-96) by (rewrite <-To;unfold wOut;rewrite !Tv_app;reflexivity). rewrite Td. unfold wOut. rewrite sD_app,length_app,Lu'. cbn [sD dlt length]. replace (S (ka+6+4)) with (S (S (ka+9))) by (clear;lia). rewrite M2. pose proof (N.le_sub_l (184*v+48) (N.of_nat (ka+9))) as Q. set (n:=184*v+48-N.of_nat (ka+9)) in *. clearbody n. clear - Yb Su Bu V Lu Q. lia. }
   rewrite E1,E2,B1,B2.
   repeat (apply andb_true_iff;split);try reflexivity;[apply Nat.leb_le;clear;lia|apply N.leb_le;clear - V Lu;lia].
 - set (y:=4*s+144-736*U). assert (Yb:y+736*U=4*s+144) by (unfold y;clear - Sl;lia). assert (Hy:(15*Z.of_N y=12800*Z.of_N U+4*G+2160)%Z) by (clear - Yb Hs;lia). assert (Yu:100*U<=y<=1000*U) by (clear - Yb Su Sl Lu;lia). assert (Yq:y=(s+36-184*U)*4) by (clear - Yb Sl;lia). clearbody y.
   assert (Ed:Z.to_N ((12*Z.of_N (184*v+48)+16+4*Z.of_N (1048576*U-s)) mod lin3e93_sweep.p4 (S (S (ka+9))))=4194304*U-y).
   { rewrite p4ZN,M2. rewrite <-(N2Z.id (4194304*U-y)). f_equal. symmetry. apply (Z.mod_unique _ _ 0%Z);[left;clear - Yu Lu;lia|clear - Yb V Su Sl Yu;lia]. }
   rewrite Ed. unfold merge_number. rewrite !M2. cbv zeta.
   replace (4194304*U-(4194304*U-y)) with y by (clear - Yu;lia). rewrite (N.mod_small y) by (clear - Yu Lu;lia).
   assert (Y4:y mod 4=0). { rewrite Yq. apply N.Div0.mod_mul. }
   assert (O1:okW (lowW y (S (ka+9)))) by (apply (fam_ok (-(4*G+2160)) L ka);[exact F3|exact Ka|exists 12800%Z;rewrite p4ZN;fold U;clear - Hy;lia|clear;lia]).
   assert (O2:okW (lowW (4*y) (ka+9+1))) by (apply (fam_ok (-(16*G+8640)) L ka);[exact F4|exact Ka|exists 51200%Z;rewrite p4ZN;fold U;clear - Hy;lia|clear;lia]).
   rewrite (win_ok y (S (ka+9)) (4*(184*v+48+1)) _ M2 Y4 O1) by (clear - Yu V Lu;lia). rewrite (okb_of _ O2).
   assert (P9:p4 (ka+9)=262144*U) by (rewrite Nat.add_comm,p4_add;reflexivity). assert (P5:p4 (ka+5)=1024*U) by (rewrite Nat.add_comm,p4_add;reflexivity).
   rewrite P9,P5. rewrite (N.div_small y) by (clear - Yu Lu;lia). change (0 mod 4=?3) with false.
   assert (D4:(4194304*U-y) mod 4=0). { replace (4194304*U-y) with ((1048576*U+184*U-s-36)*4) by (clear - Yb Yu Su Lu;lia). apply N.Div0.mod_mul. }
   rewrite D4. destruct (N.eqb_spec (4194304*U-y) 0) as [Z0|_];[exfalso;clear - Z0 Yu Lu;lia|].
   repeat (apply andb_true_iff;split);try reflexivity;try (apply Nat.leb_le;clear;lia);apply N.leb_le;clear - V Lu;lia.
Qed.
End High.
End lin3xu7_high.

Module lin3xu7_open.
(* The test of the line's opening for every level: openTest ka holds for every ka >= 5 except 7, 15, 19, 31, 32, 39, 62 and 67 (open_exact), so at every
   line level (ka = 1 mod 4) from 5 on (open_line). The tests are evaluated up to level 90; from 91 on they follow from the periodic digits of the
   numbers. *)
Local Open Scope nat_scope.
Definition sweepK (i j:Z) : Z := (1021*1025*1479*1021^(j-2)*2^(4*i-6-8*(j-2)))%Z.
Lemma sweep_yq ka i j : (1021*1025*lin3e83_law.Yq ka i j=sweepK (Z.of_nat i) (Z.of_nat j)*(87+30*lin3e93_sweep.p4 ka))%Z \/ j<2.
Proof.
 destruct (le_lt_dec 2 j) as [J|J];[left|right;exact J].
 unfold lin3e83_law.Yq,lin3e83_law.cqK,lin3e83_law.uK,sweepK. rewrite lin3e83_law.p2_pow,lin3e93_sweep.p4_eq. replace (Z.of_nat (j-2)) with (Z.of_nat j-2)%Z by lia. ring.
Qed.
Lemma sweep_ok ka i j L : lin3xu7_next.nextT (sweepK (Z.of_nat i) (Z.of_nat j)) L=true -> 2<=j -> L+2<=ka -> lin3e492_quick.next_test_at ka i j 6=true.
Proof. intros T J K. destruct (sweep_yq ka i j) as [Y|Y];[|exfalso;lia]. exact (lin3xu7_next.next_all ka i j L _ T K Y). Qed.
(* The sweep and landing tests, each from its own level on. *)
Theorem sweep_9 ka : 37<=ka -> lin3e492_quick.next_test_at ka 9 2 6=true.
Proof. intro K. apply (sweep_ok ka 9 2 35);[vm_compute;reflexivity|lia|lia]. Qed.
Theorem sweep_17 ka : 55<=ka -> lin3e492_quick.next_test_at ka 17 4 6=true.
Proof. intro K. apply (sweep_ok ka 17 4 53);[vm_compute;reflexivity|lia|lia]. Qed.
Theorem sweep_25 ka : 73<=ka -> lin3e492_quick.next_test_at ka 25 6 6=true.
Proof. intro K. apply (sweep_ok ka 25 6 71);[vm_compute;reflexivity|lia|lia]. Qed.
Theorem sweep_33 ka : 91<=ka -> lin3e492_quick.next_test_at ka 33 8 6=true.
Proof. intro K. apply (sweep_ok ka 33 8 89);[vm_compute;reflexivity|lia|lia]. Qed.
Lemma high45 : lin3xu7_high.highT 45=true. Proof. vm_compute. reflexivity. Qed.
Theorem landing ka : 47<=ka -> lin3e498_short.high_test ka 9 0 (ka+9)=(true,true) /\ lin3e495_res.upper_res ka 9 0 1=3%Z.
Proof. intro K. split;[exact (lin3xu7_high.high_all ka 45 high45 ltac:(lia))|exact (lin3xu7_high.high_three ka 45 high45 ltac:(lia))]. Qed.
Theorem open_far ka : 91<=ka -> lin3x21_open.openTest ka=true.
Proof.
 intro K. unfold lin3x21_open.openTest,lin3x06_open.youngTest,lin3x06_open.widthY.
 destruct (Nat.eqb_spec ka 22);[lia|]. destruct (Nat.eqb_spec ka 23);[lia|].
 destruct (landing ka ltac:(lia)) as (A & B). rewrite (sweep_9 ka),(sweep_17 ka),(sweep_25 ka),(sweep_33 ka),A,B by lia. reflexivity.
Qed.
Definition closed : list nat := [7;15;19;31;32;39;62;67].
Lemma open_near : forallb (fun k=>Bool.eqb (lin3x21_open.openTest k) (negb (existsb (Nat.eqb k) closed))) (seq 5 86)=true.
Proof.
 (* Levels 5 to 90 by evaluation. *)
 set (f:=fun k=>Bool.eqb (lin3x21_open.openTest k) (negb (existsb (Nat.eqb k) closed))).
 assert (E1:forallb f (seq 5 15++[31;32;39;62;67])=true) by (vm_cast_no_check (eq_refl true)).
 assert (E2:forallb (fun k=>lin3e492_quick.next_test_at k 33 8 6) (seq 78 13)=true) by (vm_cast_no_check (eq_refl true)).
 assert (E3:forallb (fun k=>negb (existsb (Nat.eqb k) closed)) (seq 20 11++seq 33 6++seq 40 22++seq 63 4++seq 68 23)=true) by (vm_cast_no_check (eq_refl true)).
 pose proof (proj1 (forallb_forall _ _) lin3x21_open.open_test_all) as A.
 apply forallb_forall. intros k I. apply in_seq in I.
 destruct (in_dec Nat.eq_dec k (seq 5 15++[31;32;39;62;67])) as [J|J];[exact (proj1 (forallb_forall _ _) E1 k J)|].
 rewrite in_app_iff,in_seq in J. cbn [In] in J.
 unfold f. rewrite (proj1 (forallb_forall _ _) E3 k ltac:(rewrite !in_app_iff,!in_seq;clear - I J;lia)).
 assert (Z0:lin3x21_open.openTest k=true);[|rewrite Z0;reflexivity].
 destruct (le_lt_dec 78 k) as [L|L];[|apply A;rewrite !in_app_iff,!in_seq;clear - I J L;lia].
 unfold lin3x21_open.openTest,lin3x06_open.youngTest,lin3x06_open.widthY.
 destruct (Nat.eqb_spec k 22);[lia|]. destruct (Nat.eqb_spec k 23);[lia|].
 destruct (landing k ltac:(lia)) as (Q1 & Q2). rewrite (sweep_9 k),(sweep_17 k),(sweep_25 k),(proj1 (forallb_forall _ _) E2 k ltac:(apply in_seq;clear - I L;lia)),Q1,Q2 by lia. reflexivity.
Qed.
(* the test, exactly, at every level from 5 on *)
Theorem open_exact ka : 5<=ka -> (lin3x21_open.openTest ka=true <-> ~In ka closed).
Proof.
 intro K. destruct (le_lt_dec 91 ka) as [L|L].
 - split;intro H;[|exact (open_far ka L)]. cbn [closed In]. lia.
 - pose proof (proj1 (forallb_forall _ _) open_near ka ltac:(apply in_seq;lia)) as T. cbv beta in T. apply eqb_prop in T. rewrite T,negb_true_iff.
   rewrite <-not_true_iff_false,existsb_exists. split;intros H I;apply H;[exists ka;split;[exact I|apply Nat.eqb_refl]|].
   destruct I as (x & X & E). apply Nat.eqb_eq in E. subst x. exact X.
Qed.
(* The line: every level 1 mod 4 from 5 on, no exception *)
Theorem open_line ka : 5<=ka -> ka mod 4=1 -> lin3x21_open.openTest ka=true.
Proof.
 intros K M. apply (proj2 (open_exact ka K)). intro I. cbn [closed In] in I.
 repeat (destruct I as [<-|I];[discriminate M|]). exact I.
Qed.
End lin3xu7_open.
