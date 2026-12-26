(* lin3xu7_ok: words with periodic digits (stage lin3xu7).  If 15*E = -a + 4^ka*z with |a| small, the base-4 digits of E are periodic of period 2
   below ka, never two 3s in a row, and lowW E N is a legal word (okW) for every N the size bound allows.  Nothing is evaluated at the level. *)
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3r14_win lin3r20_jumpc lin3e19_can lin3e213_train lin3e214_end lin3e481_mod lin3e488_res.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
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
 rewrite (digit_cut E (S k)),(digit_cut E k),D0,D1 in C. pose proof (N.mod_lt E (p4 k) ltac:(pose proof (p4_pos k);lia)) as B0.
 set (s:=E mod p4 k) in *. clearbody s. clear D0 D1 F. rewrite !pow4_S in C. set (X:=p4 k) in *. clearbody X.
 assert (C1:(16*c*Z.of_N X=225*Z.of_N X+15*Z.of_N s+a)%Z) by lia.
 assert (Hc:(c=15)%Z).
 { destruct (Z.lt_trichotomy c 15) as [Lc|[Ec|Gc]];[|exact Ec|];exfalso.
   - pose proof (Z.mul_le_mono_nonneg_r c 14 (Z.of_N X) ltac:(lia) ltac:(lia)). lia.
   - pose proof (Z.mul_le_mono_nonneg_r 16 c (Z.of_N X) ltac:(lia) ltac:(lia)). lia. }
 subst c. assert (A15:(a=15*(Z.of_N X-Z.of_N s))%Z) by lia.
 destruct Na as [Na|Na];[lia|]. apply Na. rewrite A15,Z.mul_comm. apply Z.mod_mul. lia.
Qed.
Lemma lin4 k : (3<=k)%nat -> 4*N.of_nat (k+13)+7<=p4 k*2.
Proof. intro K. induction K as [|k K IH];[vm_compute;discriminate|]. rewrite pow4_S. lia. Qed.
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
 rewrite digit_cut,N.div_add_l in T4 by (pose proof (p4_pos L);lia). rewrite (N.div_small (E mod p4 L)),N.add_0_r,N.Div0.mod_mod in T4 by (apply N.mod_lt;pose proof (p4_pos L);lia).
 split;[exact T1|]. split;[exact T2|]. split;[|split;[exact T4|exact T5]].
 destruct T3 as [T3|T3];[left;apply Z.leb_le;exact T3|right;apply Z.eqb_neq;exact T3].
Qed.
Lemma climb k : (L<=k)%nat -> (S k<ka)%nat -> exists m,(m=k \/ S m=k)%nat /\ (L<=m)%nat /\ (E/p4 m) mod 4<>3 /\ okW (lowW E m).
Proof.
 destruct fam_facts as (L4 & Ab & Na & D & O). induction 1 as [|k Lk IH];intro B;[exists L;repeat split;[left;reflexivity|constructor|exact D|exact O]|].
 destruct (IH ltac:(lia)) as (m & M & Lm & Dm & Om).
 assert (W:forall N,(m<=N)%nat -> (N<=m+13)%nat -> okW (lowW E N)).
 { intros N N1 N2. apply (okW_low E N m ltac:(lia) N1 Dm Om). pose proof (size4 m ltac:(lia)). lia. }
 destruct (N.eq_dec ((E/p4 (S k)) mod 4) 3) as [D3|D3].
 - exists k. split;[right;reflexivity|]. split;[exact Lk|]. split;[|apply W;lia].
   intro D0. refine (no_33 a ka k E ltac:(lia) _ Na F D0 D3). apply (Z.lt_le_trans _ _ _ Ab). pose proof (N.pow_le_mono_r 4 (N.of_nat L) (N.of_nat k) ltac:(lia) ltac:(lia)). lia.
 - exists (S k). split;[left;reflexivity|]. split;[lia|]. split;[exact D3|apply W;lia].
Qed.
Theorem fam_ok N : (ka<=N<=ka+10)%nat -> okW (lowW E N).
Proof.
 intro B. destruct fam_facts as (L4 & _). destruct (climb (ka-2) ltac:(lia) ltac:(lia)) as (m & M & Lm & Dm & Om).
 apply (okW_low E N m ltac:(lia) ltac:(lia) Dm Om). pose proof (size4 m ltac:(lia)). lia.
Qed.
End Family.
