(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c4_to_r14_win e210_to_e690_price e35_to_e702_origin e482_to_e575_prices e83_to_e105_model e89_to_e493_accept e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e481_mod.
(* The base-16 repunit of length w. *)
Import Individual62 lin3e213_train lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Fixpoint adjust w := match w with O => 0 | S i => 16*adjust i+1 end.
Lemma adjust_ok w : 15*adjust w=p4 w*p4 w-1.
Proof. induction w as [|w IH];[reflexivity|]. cbn [adjust]. rewrite fourS. nia. Qed.
Lemma drop_term p w a : (w<=p)%nat -> exists k, p4 p*a=p4 w*k.
Proof.
 intro H. exists (p4 (p-w)*a).
 replace (p4 p) with (p4 (w+(p-w))) by (f_equal;lia).
 rewrite p4plus. ring.
Qed.
End lin3e481_mod.

Module lin3e482_digits.
(* lin3e482_digits: the numbers that a contact tests, by their residue modulo 4^w, and the room for their digits. Loads little, so that the general theorems on the tests stand early. *)
Import lin3e35_kap lin3e83_law lin3e92_crossz lin3e481_mod lin3e482_checkwin lin3e93_sweep.
Local Open Scope Z_scope.
Lemma residue15 w y a z : 15*y=a+p4 w*z ->
 y mod p4 w=(-adjust w*a) mod p4 w.
Proof.
 intro E. replace a with (15*y-p4 w*z) by lia.
 replace (-adjust w*(15*y-p4 w*z)) with (y+(adjust w*z-y*p4 w)*p4 w).
 - rewrite Z.mod_add by (rewrite p4_eq;apply Z.pow_nonzero;lia). reflexivity.
 - replace (-adjust w*(15*y-p4 w*z)) with (-(15*adjust w)*y+adjust w*z*p4 w) by ring.
   rewrite adjust_ok. ring.
Qed.
Definition child_res ka w :=
 (-adjust w*(34574126285075+11922112513600*p4 ka)) mod p4 w.
Definition arith_test ka j :=
 wquick (Z.to_N (92*((p4 ka-1)/3)+24)) (ka+4) j 0 (Z.to_N (child_res ka (S j))).
Definition cycle_res ka i j w :=
 (-adjust w*(1600*p4 ka+275+1021*1025*Yq ka i j)) mod p4 w.
Local Open Scope nat_scope.
Definition next_test_at ka i j d :=
 wquick (Z.to_N (92*((p4 ka-1)/3)+24)) (ka+4) (ka+d) 0
   (Z.to_N (cycle_res ka i j (S (ka+d)))).
Lemma fits_digits ka d : 4<=ka -> d<=9 -> 2*S (ka+d)<=P0K ka.
Proof.
 intros H D. pose proof (pK_big ka ltac:(lia)). unfold pK in *. lia.
Qed.
End lin3e482_digits.

Module lin3xu7_ok.
(* Words with periodic digits.  If 15*E = -a + 4^ka*z with |a| small, the base-4 digits of E are periodic of period 2
   below ka, never two 3s in a row, and lowW E N is a legal word (okW) for every N the size bound allows.  Nothing is evaluated at the level. *)
(* the last digit 0 written pDp instead of pD *)
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r14_win lin3r20_jumpc lin3e19_can lin3e214_end lin3e481_mod lin3e482_digits.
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
 intros (z & H). rewrite p4ZN in H. pose proof (N.div_mod E (p4 k) ltac:(lia)) as D.
 exists (z-15*Z.of_N (E/p4 k))%Z. set (r:=E mod p4 k) in *. set (q:=E/p4 k) in *. set (X:=p4 k) in *. clearbody r q X. subst E. rewrite N2Z.inj_add,N2Z.inj_mul in H. nia.
Qed.
(* never two 3s in a row *)
Lemma no_33 a ka k E : (S (S k)<=ka)%nat -> (Z.abs a<Z.of_N (p4 k))%Z -> (a<=0 \/ a mod 15<>0)%Z -> fits a ka E ->
 (E/p4 k) mod 4=3 -> (E/p4 (S k)) mod 4<>3.
Proof.
 intros L Ab Na F D0 D1. destruct (fits_mod _ _ _ (fits_low _ _ _ _ L F)) as (c & C).
 rewrite (digit_cut E (S k)),(digit_cut E k),D0,D1 in C. pose proof (N.mod_lt E (p4 k) ltac:(pose proof (p4_pos k);(clear - H;lia))) as B0.
 set (s:=E mod p4 k) in *. clearbody s. clear D0 D1 F. rewrite !pow4_S in C. set (X:=p4 k) in *. clearbody X.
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
 { intros N N1 N2. apply (okW_low E N m ltac:((clear - L4 Lm;lia)) N1 Dm Om). pose proof (size4 m ltac:((clear - D L4 Lm; lia))). (clear - D Dm H N2; lia). }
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
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r14_win lin3r20_jumpc lin3e19_can.
Lemma Tv_small e j : e<p4 (S j) -> e mod 4=0 -> Tv (lowW e j)=e.
Proof. intros B E. pose proof (Tv_lowW e j) as T. rewrite E,N.add_0_r,(N.mod_small _ _ B) in T. exact T. Qed.
Lemma win_ok e j n M : p4 (S j)=M -> e mod 4=0 -> okW (lowW e j) -> e+n+7<=M ->
 (okb (lowW e j) && (Tv (lowW e j)+n+7<=?M))=true.
Proof. intros <- E O Sz. assert (B:e<p4 (S j)) by lia. rewrite (Tv_small e j B E),(lin3e35_mwin.okW_okb _ O). apply N.leb_le. exact Sz. Qed.
Lemma u_three ka : exists v,p4 ka=3*v+1.
Proof. induction ka as [|k [v IH]];[exists 0;reflexivity|]. exists (4*v+1). rewrite pow4_S. lia. Qed.
Lemma u_big ka : (4<=ka)%nat -> exists v,p4 ka=256*v.
Proof. intro H. exists (p4 (ka-4)). change 256 with (p4 4). rewrite <-p4_add. f_equal. f_equal. lia. Qed.
Lemma lin_u ka : (6<=ka)%nat -> 100*N.of_nat ka+100<=p4 ka.
Proof. intro H. induction H as [|k H IH];[vm_compute;discriminate|]. rewrite pow4_S. lia. Qed.
(* Yq ka i j = coreY i j*(87+30*4^ka) *)
Definition coreY (i j:nat) : Z := (1479*1021^Z.of_nat (j-2)*2^(4*Z.of_nat i-6-8*Z.of_nat (j-2)))%Z.
Lemma core_yq ka i j : lin3e83_law.Yq ka i j=(coreY i j*(87+30*lin3e93_sweep.p4 ka))%Z.
Proof. unfold lin3e83_law.Yq,lin3e83_law.cqK,lin3e83_law.uK,coreY. rewrite lin3e83_law.p2_pow,lin3e93_sweep.p4_eq. ring. Qed.
End lin3xu7_next.
