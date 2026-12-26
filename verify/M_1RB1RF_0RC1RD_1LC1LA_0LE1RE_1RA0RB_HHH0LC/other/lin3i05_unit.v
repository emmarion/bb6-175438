From L3 Require lin3e111_conv.
From Coq Require Import Arith List ZArith NArith Lia.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e92_inv lin3e51_sweepv.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val lin3f10_stage lin3e707_train lin3e707_token lin3f10_guard lin3f10_train lin3e35_kap lin3e83_law lin3e89_tokj lin3e92_crossz lin3e134_tok lin3e477_index lin3e72_ind lin3e72_join lin3e76_gap lin3e96_ind lin3e137_cnt lin3e140_dth lin3e196_num lin3e196_train lin3e456_mar lin3e456_fit lin3e705_end lin3e706_shape lin3e707_lead lin3e707_cost lin3e108_l1s lin3e105_skel lin3e123_tg lin3e111_marg lin3e714_reserve lin3f13_dead lin3e36_res lin3e478_seed lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma gap_arith A u z E V g :
 1024<=A -> 0<=u<=A -> 0<=z -> 0<=E -> 64*E<=V -> A=V*131072 -> 5*z+2=E*128673+V*44370 ->
 3*g=14-TA A u z -> A*A<=g<=1024*(A*A*A*A).
Proof.
 intros HA Hu Hz HE HV EA EY G. unfold TA in G.
 remember (5*z+2) as Y eqn:HY.
 assert (Y1:4*A<=15*Y) by lia. assert (Y2:15*Y<=6*A) by lia.
 assert (S2:0<=A*A) by (apply Z.mul_nonneg_nonneg;lia).
 assert (S3:0<=A*A*A) by (apply Z.mul_nonneg_nonneg;lia).
 pose proof (Z.mul_le_mono_nonneg_l 1024 A A ltac:(lia) HA) as A2.
 pose proof (Z.mul_le_mono_nonneg_l 1024 A (A*A) S2 HA) as A3.
 pose proof (Z.mul_le_mono_nonneg_l 1024 A (A*A*A) S3 HA) as A4.
 assert (P1:0<=A*A*A*(15*Y-4*A)) by (apply Z.mul_nonneg_nonneg;lia).
 pose proof (Z.mul_le_mono_nonneg_l (15*Y-4*A) (2*A) (A*A*A) S3 ltac:(lia)) as P2.
 pose proof (Z.mul_le_mono_nonneg_l (4*A) (15*Y) (A*A) S2 Y1) as P3.
 pose proof (Z.mul_le_mono_nonneg_l (15*Y) (6*A) (A*A) S2 Y2) as P4.
 pose proof (Z.mul_le_mono_nonneg_l (4*A) (15*Y) A ltac:(lia) Y1) as P5.
 pose proof (Z.mul_le_mono_nonneg_l (15*Y) (6*A) A ltac:(lia) Y2) as P6.
 assert (G2:3*g=14-512*(A*A*A*A)+1920*(A*A*A*Y)+96*(A*A*Y)-4*(A*Y)-24*A-64*u-21-z) by (rewrite G;ring).
 assert (B3:1024*(A*A)<=A*A*A) by (clear -A3;lia).
 assert (B4:1024*(A*A*A)<=A*A*A*A) by (clear -A4;lia).
 assert (Q1:0<=15*(A*A*A*Y)-4*(A*A*A*A)) by (clear -P1;lia).
 assert (Q2:15*(A*A*A*Y)-4*(A*A*A*A)<=2*(A*A*A*A)) by (clear -P2;lia).
 assert (Q3:4*(A*A*A)<=15*(A*A*Y)) by (clear -P3;lia).
 assert (Q4:15*(A*A*Y)<=6*(A*A*A)) by (clear -P4;lia).
 assert (Q5:4*(A*A)<=15*(A*Y)) by (clear -P5;lia).
 assert (Q6:15*(A*Y)<=6*(A*A)) by (clear -P6;lia).
 assert (Zy:z<=Y) by lia.
 clear G P1 P2 P3 P4 P5 P6 A3 A4 S2 S3 HY EA EY.
 remember (A*A*A*A) as X4. remember (A*A*A*Y) as M3. remember (A*A*A) as X3.
 remember (A*A*Y) as M2. remember (A*A) as X2. remember (A*Y) as M1.
 split;lia.
Qed.
Lemma gap_broad m gz :
 let ka:=(m+3)%nat in let i:=last_index m false in
 Nat.even m=false -> 3*Z.of_nat gz=14-tokJ ka i 2 -> broad ka (N.of_nat gz).
Proof.
 intros ka i Ev G. pose proof (last_exp m false) as E. fold i in E.
 pose proof (final_scale m false) as F. cbv zeta in F. fold ka i in F. rewrite Ev in F.
 assert (K:(3<=ka)%nat) by (unfold ka;lia).
 assert (B:64<=lin3e83_law.uK ka) by (change (4^3<=4^Z.of_nat ka);apply Z.pow_le_mono_r;lia).
 assert (P:0<2^expZ i 2) by (apply Z.pow_pos_nonneg;lia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ P) B) as D.
 assert (Y:Yq ka i 2=2^expZ i 2*(87*1479)+2^expZ i 2*lin3e83_law.uK ka*(30*1479)).
 { unfold Yq. rewrite p2_pow.
   change (1479*cqK ka*1*2^expZ i 2=2^expZ i 2*(87*1479)+2^expZ i 2*lin3e83_law.uK ka*(30*1479)). unfold cqK. ring. }
 destruct (Yq_form ka i 2 (le_n _) ltac:(unfold expZ in E;lia)) as (z & Ez & Hz).
 rewrite (tokJ_TA ka i 2 z ltac:(lia) Ez) in G.
 pose proof (proj1 (A_big ka K)) as HA. pose proof (u_le ka K) as Hu.
 assert (R:2^pK ka*(2^pK ka)<=Z.of_nat gz<=1024*(2^pK ka*(2^pK ka)*(2^pK ka)*(2^pK ka))).
 { apply (gap_arith (2^pK ka) (lin3e83_law.uK ka) z (2^expZ i 2) (2^expZ i 2*lin3e83_law.uK ka) (Z.of_nat gz) HA Hu Hz
     (Z.lt_le_incl _ _ P));[lia|rewrite F;ring|lia|exact G]. }
 unfold broad. rewrite nat_N_Z,!p4_eq.
 replace (Z.of_nat (PK ka)) with (Z.of_nat (P0K ka)+Z.of_nat (P0K ka)+2) by (unfold PK;lia).
 rewrite !Z.pow_add_r by lia.
 assert (Q:4^Z.of_nat (P0K ka)=2^pK ka*2^pK ka).
 { unfold pK. change 4 with (2*2). apply Z.pow_mul_l. }
 rewrite Q. change (4^2) with 16. lia.
Qed.
Local Open Scope nat_scope.
Lemma pinch_size m : sweep_size m=3*P0K (S m+2)+10.
Proof.
 pose proof (memo_seq_closed m) as (_ & HN & HL & _).
 pose proof (lin3e76_gap.P0K_real (S m) (seqL m) ltac:(lia) HN HL) as EP.
 unfold sweep_size,shortP,sizeC. lia.
Qed.
Lemma swept_start m b :
 Nat.odd m=true -> residue m b=1 -> snugR 5 (S m+2) KV 1 (sweep_size m) 1 (sweptC m b).
Proof.
 intros O R. destruct (start_margin m b O) as (F & mm & M & C). rewrite R in F.
 split;[exact F|]. exists mm. split;[exact M|].
 set (k:=S m+2) in *.
 change (zl (sweptC m b)) with (4*p4 (sweep_size m))%Z in *.
 rewrite sweep_volume in *. change (keep KV (p4 (PK k))) with (256*p4 (PK k))%Z.
 change UU with 4294967296%Z in C.
 assert (Xb:(1024*p4 (PK k)<=scale m^3)%Z).
 { pose proof (pinch_size m) as Sz. fold k in Sz.
   rewrite p4_eq,<-scale_q,<-Z.pow_mul_r by lia.
   assert (H:(4^(Z.of_nat (PK k)+5)<=4^(Z.of_nat (S (qS m))*3))%Z).
   { apply Z.pow_le_mono_r;[lia|]. unfold sweep_size,shortP,sizeC,qS,PK in *. lia. }
   rewrite Z.pow_add_r in H by lia. change (4^5)%Z with 1024%Z in H. lia. }
 pose proof (lin3e111_conv.p4_pos (PK k)) as Pp.
 lia.
Qed.
Theorem first_unit r k q s gz :
 rOK r -> 3<=k -> 64<=q -> q+PK k+1<=lin3e707_train.ceiling k -> snugR r k KV 1 q 1 s -> broad k gz ->
 exists d,vobj s (OA (dtsN (S (PK k))) gz)=Some d /\ snugR r k KE 1 (q+PK k+2) (rN gz) d.
Proof.
 intros R0 K Q C F (Lo & Hi).
 destruct (large_scale k K) as (P & A & B).
 pose proof (small_cost (P0K k) q ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C;lia)) as V0.
 pose proof (small_cost (P0K k) (q+PK k) ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C;lia)) as V.
 destruct (last_gap k K) as ((Lo6 & Hi6) & R6).
 destruct (unwrap_r r (p4 (PK k)) 1 q s (L6K k) R0 ltac:(lia) Q F ltac:(lia) Hi6) as (a & E1 & F1).
 rewrite R6 in F1. change (4+2 mod 2) with 4 in F1. change (flipH 1) with 0 in F1.
 change (if Nat.eqb 1 1 then q else q-1) with q in F1.
 destruct (units_any r k K1 0 q 4 a (PK k) R0 K ltac:(discriminate) ltac:(unfold PK;lia) Q
   (or_intror eq_refl) F1) as (b & E2 & F2).
 cbn [vobj dtsN vtrain]. rewrite E1,E2.
 replace (q+PK k+2) with (2+(q+PK k)) by lia.
 apply (end_r r) with (k:=K1) (h:=0) (q:=q+PK k);try assumption;try discriminate;try lia;reflexivity.
Qed.
Lemma pair_cap m :
 let k:=S m+2 in let i:=i0K k+(nnL m-3) in
 Nat.even m=false -> leftCount m=2 -> expOK i 5 /\ (capK k<=tokJ k i 5)%Z.
Proof.
 intros k i E L.
 assert (X:expOK i 5).
 { pose proof (kL_ge m). pose proof (Nat.Div0.mul_div_le k 2).
   unfold expOK,i,nnL,k,i0K in *. rewrite E. unfold kL in *. lia. }
 split;[exact X|].
 destruct (seed_cases m) as (_ & T). unfold tailSeed in T. rewrite E,L in T.
 change (2*2-1) with 3 in T.
 pose proof (stack_eq m) as H. fold k in H.
 assert (N:5<=nnL m).
 { pose proof (kL_ge m). pose proof (Nat.Div0.mul_div_le k 2). unfold nnL,k,i0K in *. rewrite E. unfold kL in *. lia. }
 pose proof (align_last m i 0 ltac:(unfold i;lia)) as Z. cbv zeta in Z.
 replace (m+3) with k in T,Z by (unfold k;lia).
 exact (price_fit k i 3 (start_at k (tailOffset m)) ltac:(unfold k;lia) ltac:(lia) X T).
Qed.
Theorem marks_read r k i q b s :
 rOK r -> 3<=k -> expOK i 5 -> (capK k<=tokJ k i 5)%Z -> 64<=q -> q+5<=lin3e707_train.ceiling k ->
 snugR r k KE 1 q b s ->
 exists d,vtrain s (GsT k i 4 (L6K k))=Some d /\ phase_r r k true (q+5) d.
Proof.
 intros R0 K X T Q C F.
 assert (M:forall j,2<=j<=5 -> broad k (mark k i j)).
 { intros j J.
   assert (Xj:expOK i j) by (unfold expOK in *;lia).
   assert (Tj:(capK k<=tokJ k i j)%Z).
   { destruct (Nat.eq_dec j 5) as [->|Nj];[exact T|].
     pose proof (tokJ_anti k i j 5 ltac:(lia) ltac:(lia) ltac:(unfold expOK in X;lia)). lia. }
   exact (proj1 (mark_price k i j K ltac:(lia) Xj Tj)). }
 destruct (last_gap k K) as (D & R).
 assert (Y:Forall (broad k) [mark k i 2;mark k i 3;mark k i 4;mark k i 5]).
 { repeat constructor;apply M;lia. }
 destruct (broad_train_r r k KE 1 _ _ R0 K ltac:(discriminate) Y D q b s Q
   ltac:(cbn [length];lia) F) as (d & V & U).
 rewrite R in U. cbn [length] in U. replace (q+4+1) with (q+5) in U by lia.
 exists d. split;[exact V|exact U].
Qed.
