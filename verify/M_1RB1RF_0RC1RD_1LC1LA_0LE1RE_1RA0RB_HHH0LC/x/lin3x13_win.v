From L3 Require lin3e20_zone lin3e28_crit lin3e28_merge lin3e38_lvk lin3e38_win lin3h15_e504_class lin3h70_root lin3x10_contact lin3x10_good lin3x10_mergeroot lin3x10_num lin3x13_words.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e9_unit lin3e35_kap lin3e35_hcr lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e41_tow lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e309_factors lin3h15_base lin3h68_root lin3b1_jump lin3s7_blk lin3e15_ucls lin3e15_inst lin3e221_loop lin3e678_scale lin3e678_range lin3e108_end lin3e15_cross lin3e9_inv lin3e716_rear.
Local Open Scope Z_scope.
Local Opaque Z.pow.
Section Size.
Variable ka : nat.
Hypothesis K7 : (7<=ka)%nat.
Let P := upperP ka.
Let K := (P-1)%nat.
Lemma k3 : (3<=ka)%nat. Proof. lia. Qed.
Lemma P_val : 3*Z.of_nat P=184*4^Z.of_nat ka-40.
Proof. exact (lin3e38_win.P2_u ka k3). Qed.
Lemma P_four : exists a,Z.of_nat P=4*a.
Proof. exists (Z.of_nat (PK ka+2)). unfold P,upperP,lin3e20_zone.Pnx. lia. Qed.
Lemma P_ok : P=S K /\ (976<=P)%nat.
Proof. pose proof (proj1 (regPL ka 1 k3)) as B. change (976<=P)%nat in B. unfold K. lia. Qed.
Lemma rest_closed x : lin3x10_contact.evenRest P K x=4*x+9*Z.of_nat K+19-128*4^Z.of_nat K.
Proof.
 destruct P_ok as [E B]. unfold lin3x10_contact.evenRest,lin3x10_contact.lowPrice.
 rewrite (KR_KU K ltac:(lia)),(KU_closed K ltac:(lia)),(UKg_gen K ltac:(lia)),!kap_kapG.
 pose proof (lin3x13_words.kap3_pred ka k3) as K3. change (kapG 3 K=(N.of_nat K+1)%N) in K3. rewrite K3.
 pose proof (UK_R P (regPL ka 1 k3)) as T. fold (tollL P) in T. rewrite T.
 pose proof (pow4_L K) as G. rewrite Nat2Z.inj_succ,Z.pow_succ_r in G by lia.
 rewrite E,lin3s7_blk.LpN_S. revert G. generalize (4^Z.of_nat K),(LpN K). clear. intros. lia.
Qed.
Lemma offset_closed x : lin3x10_contact.mergeOffset P K x=16*x+48*Z.of_nat K+112-528*4^Z.of_nat K.
Proof.
 destruct P_ok as [E B]. unfold lin3x10_contact.mergeOffset. rewrite rest_closed,(lin3x10_num.offset_gen K _ ltac:(lia)),<-E.
 pose proof (lin3x13_words.kap3_pred ka k3) as K3. change (kapG 3 K=(N.of_nat K+1)%N) in K3.
 pose proof (lin3x13_words.kap2_pred ka k3) as K2. change (kapG 2 K=(N.of_nat K)%N) in K2.
 pose proof (proj1 (proj2 (proj2 (proj2 (regPL ka 1 k3))))) as K1. change (kapG 1 P=N.of_nat P) in K1.
 rewrite K1,K2,K3,E. generalize (4^Z.of_nat K). clear. intros. lia.
Qed.
Lemma land_closed x : AP K-(lin3x10_contact.evenRest P K x-2)=136*4^Z.of_nat K-4*x-12*Z.of_nat K-28.
Proof.
 destruct P_ok as [E B]. rewrite rest_closed,(AP_closed K ltac:(lia)),kap_kapG.
 pose proof (lin3x13_words.kap3_pred ka k3) as K3. change (kapG 3 K=(N.of_nat K+1)%N) in K3. rewrite K3.
 pose proof (pow4_L K) as G. rewrite Nat2Z.inj_succ,Z.pow_succ_r in G by lia.
 revert G. generalize (4^Z.of_nat K),(LpN K). clear. intros. lia.
Qed.
Lemma four_K : 4^Z.of_nat P=4*4^Z.of_nat K.
Proof. destruct P_ok as [E B]. rewrite E,Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma fall_one x : 33*4^Z.of_nat P<=4*x -> 100*x<=835*4^Z.of_nat P -> fall (lowD ka 3) x=K.
Proof.
 intros A B. destruct P_ok as [E Bg]. unfold fall. change (dP (lowD ka 3)) with P. change (dcl (lowD ka 3)) with ucfz.
 assert (Hu:0<=Z.of_N (ub ucfz)<=3 /\ 0<=uD ucfz<=1000) by (vm_compute;repeat split;discriminate).
 apply scale_at. unfold startBand. rewrite UKg_C. pose proof (UK_R P (regPL ka 1 k3)) as T. rewrite T.
 pose proof (pow4_L K) as G. rewrite Nat2Z.inj_succ,Z.pow_succ_r in G by lia.
 rewrite four_K in A,B. pose proof (lin3e38_lvk.p4_lin K ltac:(lia)) as Pl.
 rewrite E,lin3s7_blk.LpN_S. destruct Hu as [Ub U]. clear - A B Ub U G Pl Bg E.
 revert A B Ub U G Pl. generalize (4^Z.of_nat K),(ub ucfz),(uD ucfz),(LpN K). assert (975<=K)%nat by lia. clear - H. intros. lia.
Qed.
Lemma u_big : 16384<=4^Z.of_nat ka.
Proof. change 16384 with (4^7). apply Z.pow_le_mono_r;lia. Qed.
Lemma u_add m : 4^Z.of_nat (ka+m)=4^Z.of_nat ka*4^Z.of_nat m.
Proof. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. Qed.
Lemma K_width : exists q,4^Z.of_nat K=q*4^Z.of_nat (ka+8).
Proof.
 pose proof (lin3e38_win.P2_ka ka k3) as W. change (4*ka+30<=P)%nat in W. exists (4^Z.of_nat (K-(ka+8))).
 rewrite <-Z.pow_add_r by lia. f_equal. unfold K. lia.
Qed.
Lemma size_room : (3*ka+18<=K)%nat /\ (8*N.of_nat K+11<=4^N.of_nat (ka+5))%N.
Proof.
 pose proof (lin3e38_win.P2_ka ka k3) as W. change (4*ka+30<=P)%nat in W. split;[unfold K;lia|].
 pose proof P_val as V. pose proof (u_add 5) as U. change (4^Z.of_nat 5) with 1024 in U. pose proof u_big as Ub.
 apply N2Z.inj_le. rewrite N2Z.inj_pow,nat_N_Z. change (Z.of_N 4) with 4. rewrite U. unfold K. lia.
Qed.
Lemma mod_three M a t : 0<M -> 0<=t<M -> (exists q,3*a=3*t+q*M) -> (exists b,M=3*b+1) -> a mod M=t.
Proof.
 intros HM Ht (q & E) (b & Eb).
 assert (D:q=3*(a-t-q*b)) by (rewrite Eb in E;lia).
 set (s:=a-t-q*b) in *. symmetry. apply (Z.mod_unique_pos a M s t Ht). rewrite D in E. lia.
Qed.
Lemma pow_one m : exists b,4^Z.of_nat m=3*b+1.
Proof.
 induction m as [|m [b E]];[exists 0;reflexivity|]. exists (4*b+1). rewrite Nat2Z.inj_succ,Z.pow_succ_r,E by lia. ring.
Qed.
Variable x : Z.
Hypothesis Cx : x mod mZ (ka+5)=c2K ka.
Lemma price_c2z : exists q,3*x= -1192*4^Z.of_nat ka-23+q*(4^Z.of_nat ka*4096).
Proof.
 pose proof (lin3e38_win.c2z3 ka k3) as C. unfold c2K in Cx. unfold mZ in Cx. replace (S (ka+5)) with (ka+6)%nat in Cx by lia.
 pose proof (u_add 6) as U. change (4^Z.of_nat 6) with 4096 in U. rewrite U in Cx.
 set (M:=4^Z.of_nat ka*4096) in *. assert (M0:M<>0) by (unfold M;pose proof u_big;lia).
 pose proof (Z.div_mod x M M0) as A. pose proof (Z.div_mod (c2z ka) M M0) as B. rewrite Cx in A.
 exists (3*(x/M-c2z ka/M)). rewrite <-C. lia.
Qed.
Theorem window_D : lin3e28_merge.mwin false K (ka+5) (ka+6)
 (Z.to_N (lin3x10_contact.mergeOffset P K x mod 4^Z.of_nat (S (S (ka+6)))))=true.
Proof.
 replace (S (S (ka+6))) with (ka+8)%nat by lia. destruct size_room as [S1 S2].
 destruct price_c2z as (q & E). destruct K_width as (w & W). pose proof P_val as V. pose proof u_big as Ub. destruct P_ok as [EP _].
 pose proof (u_add 8) as U8. change (4^Z.of_nat 8) with 65536 in U8.
 destruct (pow_one ka) as (b & Eb).
 set (u:=4^Z.of_nat ka) in *. set (t:=65536*u-(10240*b+4112)).
 assert (T3:3*t=3*(65536*u)-(10240*u+2096)) by (unfold t;lia).
 assert (Em:lin3x10_contact.mergeOffset P K x mod 4^Z.of_nat (ka+8)=t).
 { apply mod_three;[lia|lia| |apply pow_one]. rewrite offset_closed. rewrite W,U8 in *.
   exists (q-3*528*w-3). assert (E16:48*x=16*(-1192*u-23+q*(u*4096))) by lia.
   assert (Kv:3*Z.of_nat K=184*u-43) by lia. lia. }
 rewrite Em. apply (lin3x13_words.mwin_low ka K k3 S1 S2).
 apply N2Z.inj. rewrite N2Z.inj_add,!N2Z.inj_mul,N2Z.inj_add,N2Z.inj_mul,!N2Z.inj_pow,!nat_N_Z,Z2N.id by lia.
 change (Z.of_N 4) with 4. rewrite U8. fold u. lia.
Qed.
Theorem window_T : 0<=136*4^Z.of_nat K-4*x-12*Z.of_nat K-28 ->
 lin3e28_crit.crB K (ka+6) (Z.to_N (136*4^Z.of_nat K-4*x-12*Z.of_nat K-28))=true.
Proof.
 intro Pos. destruct size_room as [S1 S2].
 destruct price_c2z as (q & E). destruct K_width as (w & W). pose proof P_val as V. pose proof u_big as Ub. destruct P_ok as [EP _].
 pose proof (u_add 7) as U7. change (4^Z.of_nat 7) with 16384 in U7. pose proof (u_add 8) as U8. change (4^Z.of_nat 8) with 65536 in U8.
 destruct (pow_one ka) as (b & Eb). apply (lin3x13_words.crB_low ka K k3 S1 S2).
 apply N2Z.inj. rewrite N2Z.inj_add,!N2Z.inj_mul,N2Z.inj_mod,!N2Z.inj_pow,!nat_N_Z,Z2N.id by exact Pos. change (Z.of_N 4) with 4.
 set (u:=4^Z.of_nat ka) in *.
 rewrite (mod_three (4^Z.of_nat (ka+7)) _ (2560*b+1028));[lia|lia|lia| |apply pow_one].
 rewrite W,U8,U7. exists (3*136*4*w-q). assert (Kv:3*Z.of_nat K=184*u-43) by lia. lia.
Qed.
End Size.
Lemma price_class n C : (7<=level n)%nat -> lin3h68_root.firstOverL true (level n) C ->
 lin3x10_mergeroot.priceAt n C mod mZ (level n+5)=c2K (level n).
Proof.
 intros K7 F. unfold lin3x10_mergeroot.priceAt. pose proof (lin3h70_root.bottom_ageL true (level n) C K7 F) as Age.
 pose proof (Nat.Div0.mul_div_le (C+1) 2) as X.
 rewrite lin3h70_root.bottom_priceL by (clear - K7;lia).
 assert (J:(markerAt 2 C<S C)%nat) by (unfold lin3e259_index.markerAt;clear - X;lia).
 assert (Y:(@lin3h15_base.first_date true (level n)+S (markerAt 2 C)<=S C)%nat).
 { unfold lin3e259_index.markerAt. revert Age X. generalize (@lin3h15_base.first_date true (level n)), ((C+1)/2)%nat. clear. intros. lia. }
 exact (proj2 (@lin3h15_e504_class.marker_class true (level n) (S C) (markerAt 2 C) ltac:(clear - K7;lia) J) Y).
Qed.
Theorem merge_win_gen n C : (7<=level n)%nat -> lin3h68_root.firstOverL true (level n) C ->
 33*root_power (level n)<=4*lin3x10_mergeroot.priceAt n C -> 100*lin3x10_mergeroot.priceAt n C<=835*root_power (level n) ->
 lin3x10_good.mergeWin n C.
Proof.
 intros K7 F A B. pose proof (price_class n C K7 F) as Cx. revert Cx A B. unfold lin3x10_good.mergeWin. cbv zeta.
 generalize (lin3x10_mergeroot.priceAt n C). revert K7. generalize (level n). clear. intros ka K7 x Cx A B. unfold root_power in A,B.
 pose proof (fall_one ka K7 x A B) as Fa. pose proof (four_K ka K7) as F4. destruct (P_ok ka K7) as [E Bg].
 destruct (P_four ka K7) as (a & Pa).
 pose proof (window_D ka K7 x Cx) as WD. pose proof (window_T ka K7 x Cx) as WT.
 rewrite (offset_closed ka K7 x) in WD. match goal with |- context [(AP ?k-?r)%Z] => replace (AP k-r)%Z with (136*4^Z.of_nat (upperP ka-1)-4*x-12*Z.of_nat (upperP ka-1)-28)%Z by (symmetry;exact (land_closed ka K7 x)) end.
 rewrite (offset_closed ka K7 x),(rest_closed ka K7 x).
 set (P:=upperP ka) in *. set (K:=(P-1)%nat) in *.
 pose proof (lin3e38_lvk.p4_lin K ltac:(clear - Bg E;lia)) as Pl.
 assert (F5:4^Z.of_nat (S K)=4*4^Z.of_nat K) by (rewrite Nat2Z.inj_succ,Z.pow_succ_r by (clear;lia);reflexivity).
 rewrite F4 in A,B. rewrite F5.
 assert (KP:Z.of_nat K=4*a-1) by (clear - Pa E;lia).
 assert (X4:exists c,4^Z.of_nat K=4*c).
 { exists (4^Z.of_nat (K-1)). rewrite <-Z.pow_succ_r by (clear;lia). f_equal. clear - E Bg. lia. }
 assert (Kb:975<=Z.of_nat K) by (clear - E Bg;lia).
 destruct (size_room ka K7) as [Sr _]. change (3*ka+18<=K)%nat in Sr.
 split;[exact Fa|]. clear Fa.
 assert (Pos:0<=136*4^Z.of_nat K-4*x-12*Z.of_nat K-28) by (revert A B Pl Kb;generalize (4^Z.of_nat K),(Z.of_nat K);clear;intros;lia).
 split;[revert A B Pl Kb;generalize (4^Z.of_nat K),(Z.of_nat K);clear;intros;lia|].
 split;[revert A B Pl Kb;generalize (4^Z.of_nat K),(Z.of_nat K);clear;intros;lia|].
 split;[exists false,(ka+5)%nat,(ka+6)%nat;exact WD|].
 destruct X4 as (c & X4).
 split.
 { rewrite X4,KP. replace (4*x+9*(4*a-1)+19-128*(4*c)) with (2+(x+9*a+2-128*c)*4) by ring. rewrite Z_mod_plus_full. reflexivity. }
 split;[split;[exact Pos|revert A B Pl Kb;generalize (4^Z.of_nat K),(Z.of_nat K);clear;intros;lia]|].
 split.
 { rewrite X4,KP. replace (136*(4*c)-4*x-12*(4*a-1)-28) with ((136*c-x-12*a-4)*4) by ring. apply Z_mod_mult. }
 exists (ka+6)%nat. split;[clear - Sr;lia|exact (WT Pos)].
Qed.
