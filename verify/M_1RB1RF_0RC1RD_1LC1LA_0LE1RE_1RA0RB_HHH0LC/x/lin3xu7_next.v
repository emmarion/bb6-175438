(* lin3xu7_next: the four sweep tests of the line's opening, next_test_at ka i j 6, for every level ka >= L+2 (stage lin3xu7).
   The residue tested is exactly t = (1600*4^ka + 275 + 87*K)/15, K a constant of the pair (i,j): no wrap round 4^(ka+7), no rounding. *)
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3r14_win lin3r20_jumpc lin3e19_head lin3e19_can lin3e28_cert lin3e482_checkwin lin3e492_quick lin3e492_cycle lin3xu7_ok.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma Tv_small e j : e<p4 (S j) -> e mod 4=0 -> Tv (lowW e j)=e.
Proof. intros B E. pose proof (Tv_lowW e j) as T. rewrite E,N.add_0_r,(N.mod_small _ _ B) in T. exact T. Qed.
Lemma win_ok e j n M : p4 (S j)=M -> e mod 4=0 -> okW (lowW e j) -> e+n+7<=M ->
 (okb (lowW e j) && (Tv (lowW e j)+n+7<=?M))=true.
Proof. intros <- E O Sz. assert (B:e<p4 (S j)) by lia. rewrite (Tv_small e j B E),(okb_of _ O). apply N.leb_le. exact Sz. Qed.
(* the word of w3B: the recoding rpu of e is the word of 4^(j+1)-2e-2, its last digit written pDp *)
Lemma w3_ok e j n : (e+2)*4<=p4 j*4 -> e mod 16=12 -> (2<=j)%nat -> okW (lowW (p4 (S j)-2*e-8) j) -> n+3<=2*e+2 -> w3B n (lowW e j)=true.
Proof.
 intros B E J O Sz. destruct j as [|[|m]];[lia|lia|]. set (P:=p4 (S (S m))) in *.
 assert (EP:p4 (S (S (S m)))=4*P) by apply pow4_S. rewrite EP in O.
 assert (P16:16<=P). { unfold P. rewrite !pow4_S. pose proof (p4_pos m). lia. }
 rewrite lowW_S. assert (D0:e/4^N.of_nat (S (S m))=0) by (apply N.div_small;fold P;lia). rewrite D0. change (pairOf (0 mod 4)) with pD.
 unfold w3B. change (plo pD) with 1%nat. set (v:=lowW e (S m)). assert (Hv:NF v) by apply NF_lowW. assert (Lv:length v=S m) by apply lowW_length.
 assert (E4:e mod 4=0) by lia.
 assert (Tv0:Tv v=e) by (apply Tv_small;[fold P;lia|exact E4]).
 pose proof (Tv_rp v 1 Hv ltac:(lia)) as R. rewrite rpf_split in R. rewrite Tv0,Lv in R. fold P in R.
 assert (Lb:lastb 1 v=0%nat).
 { unfold v. clear - E. revert E. generalize 1%nat as b. revert e. induction m as [|m IH];intros e b E.
   - cbn [lowW lastb]. change (4^N.of_nat 1) with 4. replace ((e/4) mod 4) with 3;[reflexivity|].
     pose proof (N.div_mod e 16 ltac:(lia)) as D. rewrite E in D. rewrite D. replace (16*(e/16)+12) with ((4*(e/16)+3)*4) by lia. rewrite N.div_mul by lia. rewrite N.add_comm,(N.mul_comm 4),N.Div0.mod_add. reflexivity.
   - rewrite lowW_S. cbn [lastb]. apply IH. exact E. }
 rewrite Lb in R. change (f0 0) with pC in R. rewrite Tv_app in R. cbn [Tv tdg length] in R. change (4^N.of_nat 1) with 4 in R.
 set (w:=rpu 1 v) in *. assert (Lw:length w=S m) by (unfold w;rewrite rpu_length;exact Lv).
 assert (Nw:NF w) by (unfold w;apply NF_rpu).
 assert (T1:Tv (w++[pD])=4*P-2*e-8) by (rewrite Tv_app;cbn [Tv tdg length];lia).
 assert (T2:Tv (w++[pDp])=4*P-2*e-8) by (rewrite Tv_app in *;exact T1).
 assert (W:lowW (4*P-2*e-8) (S (S m))=w++[pD]).
 { rewrite <-T1. replace (S (S m)) with (length (w++[pD])) by (rewrite length_app,Lw;cbn [length];lia). apply lowW_self. apply NF_app. split;[exact Nw|repeat constructor]. }
 rewrite W in O. rewrite (okb_of _ (okW_last w Nw O)),T2,length_app,Lw. cbn [length andb]. replace (S m+1)%nat with (S (S m)) by lia.
 rewrite EP. apply N.leb_le. lia.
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
   pose proof (N.pow_le_mono_r 4 (N.of_nat L) (N.of_nat ka) ltac:(lia) ltac:(lia)). unfold U. lia. }
 assert (M:p4 (S (ka+6))=16384*U). { replace (S (ka+6)) with (7+ka)%nat by lia. rewrite p4_add. reflexivity. }
 assert (exists t,(15*Z.of_N t=1600*Z.of_N U+A)%Z) as (t & Ht).
 { exists (Z.to_N (320*Z.of_N v+(1600+A)/15)). pose proof (Z.div_mod (1600+A) 15 ltac:(lia)) as D. rewrite Z.add_mod,T3 in D by lia. change ((1600 mod 15+5) mod 15)%Z with 0%Z in D.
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
 pose proof (N.div_mod t 256 ltac:(lia)) as Dt. rewrite T256 in Dt. set (h:=t/256) in *. clearbody h.
 rewrite (N.mod_small (2*t+2)) by lia. rewrite (N.mod_small (16384*U-(2*t+2))) by lia.
 replace ((4*(16384*U-(2*t+2))+8) mod (16384*U)) with (16384*U-8*t).
 2:{ replace (4*(16384*U-(2*t+2))+8) with (16384*U-8*t+3*(16384*U)) by lia. rewrite N.Div0.mod_add. symmetry. apply N.mod_small. lia. }
 rewrite (N.mod_small (t+3)) by lia.
 replace (t mod 4) with 1 by (rewrite Dt;replace (256*h+189) with (1+(64*h+47)*4) by lia;rewrite N.Div0.mod_add;reflexivity). change (1=?3) with false. cbv iota.
 rewrite T256. change (189=?189) with true.
 assert (O1:okW (lowW (16384*U-(2*t+2)) (ka+6))).
 { apply (fam_ok (2*A+30) L ka);[exact F1|exact Ka|exists (15*16384-3200)%Z;rewrite p4ZN;fold U;lia|lia]. }
 assert (O2:okW (lowW (16384*U-8*t) (ka+6))).
 { apply (fam_ok (8*A) L ka);[exact F2|exact Ka|exists (15*16384-12800)%Z;rewrite p4ZN;fold U;lia|lia]. }
 assert (O3:okW (lowW (t+3) (ka+6))).
 { apply (fam_ok (-(A+45)) L ka);[exact F3|exact Ka|exists 1600%Z;rewrite p4ZN;fold U;lia|lia]. }
 assert (O4:okW (lowW (p4 (S (ka+6))-2*(t-1)-8) (ka+6))).
 { rewrite M. apply (fam_ok (2*A+90) L ka);[exact F4|exact Ka|exists (15*16384-3200)%Z;rewrite p4ZN;fold U;lia|lia]. }
 assert (M4:forall q r,r mod 4=0 -> (4*q+r) mod 4=0) by (intros q r H;rewrite N.add_comm,N.mul_comm,N.Div0.mod_add;exact H).
 rewrite (win_ok (16384*U-(2*t+2)) (ka+6) (4*(92*v+24)) _ M);[| |exact O1|lia].
 2:{ replace (16384*U-(2*t+2)) with (4*(4096*U-128*h-95)+0) by lia. apply M4. reflexivity. }
 rewrite (win_ok (16384*U-8*t) (ka+6) (8*(92*v+24)) _ M);[| |exact O2|lia].
 2:{ replace (16384*U-8*t) with (4*(4096*U-2*t)+0) by lia. apply M4. reflexivity. }
 rewrite (win_ok (t+3) (ka+6) (4*(92*v+24)) _ M);[| |exact O3|lia].
 2:{ replace (t+3) with (4*(64*h+48)+0) by lia. apply M4. reflexivity. }
 rewrite (w3_ok (t-1) (ka+6) (4*(92*v+24))).
 2:{ replace (ka+6)%nat with (6+ka)%nat by lia. rewrite p4_add. fold U. change (p4 6) with 4096. lia. }
 2:{ rewrite Dt. replace (256*h+189-1) with (12+(16*h+11)*16) by lia. rewrite N.Div0.mod_add. reflexivity. }
 2:lia. 2:exact O4. 2:lia.
 assert (P4:p4 (ka+4)=256*U) by (rewrite Nat.add_comm,p4_add;reflexivity). rewrite P4.
 repeat (apply andb_true_iff;split);try reflexivity;try (apply Nat.leb_le;lia);apply N.leb_le;lia.
Qed.
End Next.
