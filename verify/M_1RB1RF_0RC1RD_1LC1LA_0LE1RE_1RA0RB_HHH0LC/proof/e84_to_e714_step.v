(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e105_to_e107_skel e105_to_e608_balance e105_to_e707_train e106_to_e194_cut e111_to_e612_bound e131_to_f44_vnil e27_to_xv8_fall
 e395_to_e395_start e395_to_e761_measure e477_to_f03_head e51_to_e111_item e54_to_e121_law e72_to_e74_stk e74_to_e196_spill e74_to_e84_seq
 e77_to_perf_ta e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor.
From L3 Require lin3e84_d4.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e131_tgw.
Import lin3b1_jump lin3e51_wakef lin3e82_word lin3e93_sweep lin3e105_skel lin3e107_sweep lin3e107_skel lin3e111_conv lin3e111_marg lin3e123_tg
 lin3e131_foldw.
Local Open Scope nat_scope.
Lemma mv3_le n z : (1 <= n -> 0 <= z -> mv3Z n z <= mvnZ n z)%Z.
Proof.
  intros Hn Hz. unfold mv3Z, mvnZ. assert (0 <= n * z)%Z by nia.
  assert (z + 6 <= 2 * (n + 1) * (2 * n * z + 4 * (n + 1)) + 4 * (n + 2) + 1)%Z by nia. nia.
Qed.
Lemma mv3_nn n z : (0 <= n -> 0 <= z -> 0 <= mv3Z n z)%Z. Proof. unfold mv3Z. nia. Qed.
Lemma frz1F_mg Hd q Iv p m : 2 <= q -> Mg (K1, Hd, q, Iv) m -> (BQ q <= m)%Z -> (BQ q <= Z.of_N (6 * LpN p))%Z -> bres Iv = 1 ->
  exists s', frz1F Hd q Iv p = Some s' /\ (Mg s' (2 * m - Z.of_N (6 * LpN p) - 40) /\ 2 * zl s' = 4 * zl (K1, Hd, q, Iv))%Z.
Proof.
  intros Hq HM Hm Hh HL. unfold BQ in *. cbv zeta in *. polys q.
  pose proof (p4S' q) as PS. pose proof (p4_pos q) as PP. pose proof (p4_pred q ltac:(lia)) as PM. pose proof (p4_pos (q - 1)) as PP1.
  unfold frz1F. cbv zeta. unfold lval. generalize dependent (Z.of_N (6 * LpN p)). intros room Hh.
  destruct Hd as [|hd [|hd2 Hd]]; cbn [Mg] in HM; [| |contradiction].
  - cbn [hv]. destruct HM as [HM|HM]; fin_mg2.
  - destruct HM as [Hhd HM]. cbn [hv]. destruct hd as [|[|hd]]; [| |lia]; fin_mg2.
Qed.
Lemma frzv3F_mg Hd q Iv p m : 2 <= q -> Mg (KV, Hd, q, Iv) m -> (BQ q <= m)%Z -> (BQ q <= Z.of_N (6 * LpN p))%Z -> 2 <= bres Iv <= 3 ->
  exists s', frzv3F Hd q Iv p = Some s' /\ (Mg s' (m / 2 - Z.of_N (6 * LpN p) - 16) /\ 2 * zl s' = 1 * zl (KV, Hd, q, Iv))%Z.
Proof.
  intros Hq HM Hm Hh HL. unfold BQ in *. cbv zeta in *. polys q.
  pose proof (mv3_le (2 * Z.of_nat q) (Z.of_nat q) ltac:(lia) ltac:(lia)) as V1. pose proof (mv3_le (2 * Z.of_nat q - 1) (Z.of_nat q) ltac:(lia) ltac:(lia)) as V2.
  pose proof (mv3_nn (2 * Z.of_nat q) (Z.of_nat q) ltac:(lia) ltac:(lia)) as V3. pose proof (mv3_nn (2 * Z.of_nat q - 1) (Z.of_nat q) ltac:(lia) ltac:(lia)) as V4.
  pose proof (p4S' q) as PS. pose proof (p4_pos q) as PP. pose proof (p4_pred q ltac:(lia)) as PM. pose proof (p4_pos (q - 1)) as PP1.
  unfold frzv3F. cbv zeta. unfold lval. generalize dependent (Z.of_N (6 * LpN p)). intros room Hh.
  generalize dependent (mv3Z (2 * Z.of_nat q) (Z.of_nat q)). generalize dependent (mv3Z (2 * Z.of_nat q - 1) (Z.of_nat q)). intros v2 V2 V4 v1 V1 V3.
  destruct Hd as [|hd [|hd2 Hd]]; cbn [Mg] in HM; [| |contradiction].
  - cbn [hv]. destruct HM as [HM|HM]; fin_mg2.
  - destruct HM as [Hhd HM]. cbn [hv]. destruct hd as [|[|hd]]; [| |lia]; fin_mg2.
Qed.
Lemma frz1F_sk Hd q Iv p s' : frz1F Hd q Iv p = Some s' -> bres Iv = 1 ->
  fits s' (K1, flipH (length Hd), (if Nat.eqb (length Hd) 1 then S q else q), 0).
Proof.
  intros HV CO. unfold frz1F in HV. cbv zeta in HV. pose proof (LpN_m4 p) as LM.
  destruct Hd as [|hd [|hd2 Hd]]; ifs HV; apply Some_inj in HV; subst s'; unfold fits, bokP, flipH; cbn [length Nat.eqb];
    (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); left; (split; [(clear;lia)|]);
    unfold bres in *; generalize dependent (p4 q); generalize dependent (LpN p); intros; (clear - CO LM;lia).
Qed.
Lemma frzv3F_sk Hd q Iv p s' : frzv3F Hd q Iv p = Some s' -> 2 <= bres Iv <= 3 ->
  fits s' (KE, flipH (length Hd), (if Nat.eqb (length Hd) 1 then q else q - 1), 4).
Proof.
  intros HV CO. unfold frzv3F in HV. cbv zeta in HV. pose proof (LpN_m4 p) as LM.
  destruct Hd as [|hd [|hd2 Hd]]; ifs HV; bools;
    (assert (HQ : 1 <= q) by lia); destruct (p4_m4 q HQ) as [e Ee];
    apply Some_inj in HV; subst s'; unfold fits, bokP, flipH; cbn [length Nat.eqb];
    (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); right; left; (split; [reflexivity|]);
    unfold bres in *; rewrite Ee; generalize dependent (LpN p); intros; (clear - CO Ee LM;lia).
Qed.
Lemma bchk_fz p g2 : fzOK p -> 1 <= p -> (bneed p <= g2)%N -> bchk p g2 = true.
Proof. intros HO Hp Hg. unfold fzOK in HO. unfold bchk. rewrite HO, Nat.eqb_refl. apply andb_true_iff; split; [apply andb_true_iff; split; [apply Nat.leb_le; lia|reflexivity]|apply N.leb_le; lia]. Qed.
End lin3e131_tgw.

Module lin3e84_i4.
Import lin3e74_rec lin3e84_seq lin3e84_d4 lin3perf_ta.
Lemma cF4_eq : cFS 2 = Z.of_N r4_cF.
Proof. destruct (lin3e72_join.memo_seq_closed 2) as (_ & HN & HL & _). rewrite (cFS_odd 2 eq_refl), (tAz_short 3 _ (le_S _ _ (le_S _ _ (le_n 1))) HN HL), seq2_eq. apply Z.eqb_eq. vm_cast_no_check (eq_refl true). Qed.
Local Open Scope N_scope.
End lin3e84_i4.

Module lin3e406_eval.
Import lin3b1_jump lin3e35_kap lin3e106_ea lin3e395_band lin3e406_wake lin3e106_kc lin3e197_guard lin3e108_end lin3e84_i4 lin3e91_chain.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma start_mod fb : initial_width 2 fb mod 4=3.
Proof.
 unfold initial_width. rewrite wake5,perf04_lp.lp3_eq. unfold WkGen. rewrite N_nat_Z.
 pose proof (kap2_P0 5 ltac:(lia)) as K. rewrite P0K_5 in K. rewrite K.
 vm_compute. reflexivity. Qed.
Lemma thr_mod : thrD 2 mod 4=2.
Proof.
 unfold thrD. rewrite roomNeed_eq,perf04_lp.lp4_eq,cF4_eq.
 vm_compute. reflexivity. Qed.
Lemma minimum n : (3<=S (S n)+2)%nat ->
 let p:=P0K (S (S n)+2) in
 (1<=p)%nat -> minGap n=2*Z.of_N (LpN p)+3*Z.of_nat p-1.
Proof.
 intros B p L. pose proof (UKg_gen p L) as E. unfold UKg in E.
 pose proof (kap3_P0K _ B) as K. fold p in K. rewrite kap_kapG,K,LpN_eq in E. unfold minGap. fold p. rewrite LpN_eq. lia.
Qed.
Lemma min_mod : minGap 2 mod 4=2.
Proof.
 rewrite minimum by (try lia;apply Nat2Z.inj_le;vm_compute;discriminate).
 vm_compute. reflexivity. Qed.
End lin3e406_eval.

Module lin3e714_reserve.
Import lin3e105_skel lin3e111_marg lin3e123_tg lin3e707_guard lin3e93_sweep.
Local Open Scope Z_scope.
Notation keep := lin3xs6_rel.keep.
Definition margin r X k h q b s := lin3xs6_rel.marginF r X k h q b s.
Theorem margin_start X k h q b s :
 safeFold X k h q b s -> margin 8 X k h q b s.
Proof. intro H. apply lin3xs6_rel.marginF_low;[lia|]. exact (lin3xs6_rel.margin_start X k h q b s H). Qed.
Lemma bounds r X k h q b s :
 1<=r -> 64<=X -> BQ q<=X -> margin r X k h q b s ->
 exists m,Mg s m /\ BQ q<=m /\ lin3xs6_rel.dn r*zl s<=lin3xs6_rel.nu r*(m-keep k X).
Proof. exact (lin3xs6_rel.boundsX r X k h q b s). Qed.
Lemma lift_reserve r X Y k h q b s :
 1<=r -> 0<=X -> 0<=Y ->
 lin3xs6_rel.liftR r Y q ->
 margin r X k h q b s -> margin (r+1) Y k h q b s.
Proof. exact (lin3xs6_rel.liftF_R r X Y k h q b s). Qed.
End lin3e714_reserve.

Module lin3e707_lead.
Import lin3e83_law lin3e92_crossz lin3e92_inv lin3e134_tok lin3e36_res lin3e96_ind lin3e137_cnt lin3e478_seed lin3e478_ratio lin3e705_end
 lin3e706_shape.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma price_fit k i a x :
 3<=k -> (x=pK k+6-4*Z.of_nat i)%Z -> expOK i (a+2) ->
 bracket (cqK k) x a -> (capK k<=tokJ k i (a+2))%Z.
Proof.
 intros K L E (X & T & _).
 apply (proj2 (cross_Y k K i (a+2) ltac:(lia) E)).
 unfold Yq. rewrite p2_pow.
 replace (a+2-2) with a by lia.
 change (5*(1479*cqK k*1021^Z.of_nat a*2^(4*Z.of_nat i-6-8*Z.of_nat a))<2^pK k)%Z.
 set (e:=(4*Z.of_nat i-6-8*Z.of_nat a)%Z).
 assert (A:(0<=e)%Z) by (unfold expOK in *;unfold e;lia).
 replace (5*(1479*cqK k*1021^Z.of_nat a*2^e))%Z with (price (cqK k) a*2^e)%Z by (unfold price;ring).
 replace (2^pK k)%Z with (limit x a*2^e)%Z.
 - apply Z.mul_lt_mono_pos_r;[apply Z.pow_pos_nonneg;lia|exact T].
 - unfold limit. rewrite <-Z.pow_add_r by (unfold e in *;lia). f_equal. unfold e. lia.
Qed.
End lin3e707_lead.

Module lin3f10_mark.
Import lin3e35_kap lin3e83_law lin3e92_crossz lin3e92_inv lin3e134_tok lin3e36_res lin3e96_ind lin3e137_cnt lin3e478_seed lin3e705_end lin3e706_shape
 lin3e707_lead lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma last_index_odd m :
 let k:=S m+2 in let i:=i0K k+(nnL m-2) in
 Nat.even m=false -> leftCount m=1 ->
 expOK i 3 /\ (capK k<=tokJ k i 3)%Z /\
 (4*Z.of_nat i=pK k-2*Z.of_nat k-15)%Z.
Proof.
 intros k i E L. pose proof (final_exp m) as D. cbv zeta in D.
 unfold endIndex,tailSeed in D. rewrite E,L in D.
 replace (nnL m+1-1) with (nnL m) in D by lia.
 change (expOK i 3) in D. split;[assumption|].
 destruct (seed_cases m) as (_ & T).
 unfold tailSeed in T. rewrite E,L in T.
 pose proof (stack_eq m). fold k in H.
 assert (N:2<=nnL m).
 { unfold nnL. pose proof (kL_ge m). pose proof (Nat.Div0.mul_div_le (S m+2) 2).
   unfold kL,i0K in *. rewrite E. lia. }
 pose proof (align_last m i 0 ltac:(unfold i;lia)) as Z. cbv zeta in Z.
 replace (m+3) with k in T,Z by (unfold k;lia).
 split.
 - exact (price_fit k i 1 (start_at k (tailOffset m)) ltac:(unfold k;lia) ltac:(lia) D T).
 - unfold start_at,tailOffset in Z. rewrite E,L in Z. lia.
Qed.
Local Open Scope Z_scope.
Lemma floor_arith w U Y B X :
 0<w -> 16384<=U -> 0<=Y -> Y*(U*536870912)=1510059*(87+30*U)*w ->
 0<=B<=1921*(w*w*w) -> X=16*(w*w*w*w) -> 4*(Y*B)<=41*X.
Proof.
 intros W HU HY E HB ->.
 assert (A:Y*536870912<=45311000*w).
 { apply (Z.mul_le_mono_pos_r _ _ U);[lia|]. (clear - E HU W; nia). }
 assert (C:Y*B<=Y*(1921*(w*w*w))) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (0<w*w*w) by nia.
 assert (D:Y*536870912*(w*w*w)<=45311000*w*(w*w*w)) by (apply Z.mul_le_mono_nonneg_r;lia).
 nia.
Qed.
Theorem mark_floor m :
 let k:=(S m+2)%nat in let i:=(i0K k+(nnL m-2))%nat in
 (4<=m)%nat -> Nat.even m=false -> leftCount m=1%nat ->
 87*p4 (PK k)<=4*tokJ k i 3.
Proof.
 intros k i M E L. destruct (last_index_odd m E L) as (X & _ & I). fold k i in X,I.
 pose proof (p_big k ltac:(unfold k;lia)) as PB.
 unfold tokJ. cbv zeta. unfold Bq,Yq. cbv zeta. rewrite !p2_pow.
 set (p:=pK k) in *.
 change (Z.of_nat (3-2)) with 1.
 replace (4*Z.of_nat i-6-8*1) with (p-2*Z.of_nat k-29) by lia.
 assert (K0:0<=p-2*Z.of_nat k-29) by (unfold expOK in X;lia).
 set (w:=2^p). assert (W:2^211<=w) by (apply Z.pow_le_mono_r;unfold p,pK in *;lia).
 assert (W0:0<w) by (unfold w;apply Z.pow_pos_nonneg;lia).
 set (U:=lin3e83_law.uK k). assert (HU:16384<=U).
 { unfold U,lin3e83_law.uK. change 16384 with (4^7). apply Z.pow_le_mono_r;unfold k;lia. }
 set (Y:=1479*cqK k*1021^1*2^(p-2*Z.of_nat k-29)).
 assert (EY:Y*(U*536870912)=1510059*(87+30*U)*w).
 { unfold Y,cqK. fold U. unfold w.
   replace p with ((p-2*Z.of_nat k-29)+(2*Z.of_nat k+29)) at 2 by (clear - k p; lia).
   rewrite (Z.pow_add_r 2 (p-2*Z.of_nat k-29)) by lia.
   rewrite (Z.pow_add_r 2 (2*Z.of_nat k)) by lia.
   rewrite Z.pow_mul_r by lia. change (2^2) with 4. fold (lin3e83_law.uK k). fold U.
   change (2^29) with 536870912. ring. }
 assert (Y0:0<=Y) by (unfold Y,cqK;fold U;apply Z.mul_nonneg_nonneg;[(clear - HU PB U W p w;lia)|apply Z.pow_nonneg;(clear;lia)]).
 replace (3*p+7) with (p+p+p+7) by lia. replace (2*p+5) with (p+p+5) by lia.
 replace (4*p+9) with (p+p+p+p+9) by lia.
 rewrite !Z.pow_add_r by (first [clear - PB p; lia | clear; lia | lia]). fold w.
 assert (EX:p4 (PK k)=16*(w*w*w*w)).
 { rewrite p4_eq. unfold PK. replace (Z.of_nat (2*P0K k+2)) with (p+p+2) by (unfold p,pK;lia).
   change 4 with (2^2) at 1. rewrite <-Z.pow_mul_r by lia.
   replace (2*(p+p+2)) with (p+p+p+p+4) by lia. rewrite !Z.pow_add_r by (clear - PB p;lia). fold w. lia. }
 set (B:=15*(w*w*w*2^7)+3*(w*w*2^5)-w*2^2).
 assert (HB:0<=B<=1921*(w*w*w)) by (unfold B;change  (2^7) with 128;change (2^5) with 32;change (2^2) with 4;
   assert (V:4096<=w) by (apply Z.le_trans with (2:=W);vm_compute;discriminate);clear - V;
   assert (V2:0<=w*w) by apply Z.square_nonneg;
   assert (V3:96*(w*w)<=w*(w*w)) by (apply Z.mul_le_mono_nonneg_r;lia);
   assert (V1:w*1<=w*w) by (apply Z.mul_le_mono_nonneg_l;lia);lia).
 pose proof (floor_arith w U Y B _ W0 HU Y0 EY HB EX) as F.
 assert (Q:0<=(320*U+103+Y)/5) by (apply Z.div_pos;(clear - HU PB U W Y Y0 k p w;lia)).
 change (2^9) with 512. change (2^3) with 8. rewrite EX. rewrite EX in F. revert F Q W0. generalize ((320*U+103+Y)/5). generalize (Y*B). generalize (w*w*w*w). generalize w. clear. intros;lia.
Qed.
End lin3f10_mark.

Module lin3e714_step.
Import lin3e105_skel lin3e111_marg lin3e123_tg lin3e714_reserve lin3e93_sweep.
Local Open Scope Z_scope.
Theorem bank_marker r X k h q b s g :
 1<=r -> BQ q<=X -> 64<=X -> (64<=q)%nat -> k<>KV -> margin r X k h q b s ->
 mkGc k b q<=Z.of_N g -> Z.of_N g<=64*X ->
 exists d,vmk s g=Some d /\ margin r X k h (S q) (rN g) d.
Proof.
 intros R0 Q0 A Q K F L U.
 destruct (bounds _ _ _ _ _ _ _ R0 A Q0 F) as (m & M & B & C).
 destruct F as (F & _). destruct s as [[[j Hd] p] I].
 pose proof F as (-> & _ & -> & R).
 destruct (vmk_mgR k Hd q I g m ltac:(lia) M B
    (Z.le_trans _ _ _ (mkGc_ok k b _ q R) L)) as (d & E & H & D).
 exists d. split;[exact E|]. split.
 - eapply vmk_sk;[exact E|exact F|]. destruct k;[reflexivity|reflexivity|contradiction].
 - eexists. split;[exact H|].
   unfold mkR,mkM,keep in *. destruct k;[| |contradiction];cbn [isV] in *;
    exact (lin3xs6_rel.marker_marginF _ _ _ _ _ _ R0 A U D C).
Qed.
Theorem bank_end r X k h q s g k' h' q' :
 1<=r -> BQ q<=X -> 64<=X -> (64<=q)%nat -> k<>KV -> margin r X k h q 2 s ->
 BQ q<=Z.of_N g -> Z.of_N g<=64*X ->
 kend (k,h,q,2%nat) true (rN g)=Some (k',h',q',rN g) ->
 exists d,vend s true g=Some d /\ margin r X k' h' q' (rN g) d.
Proof.
 intros R0 Q0 A Q K F L U T.
 destruct (bounds _ _ _ _ _ _ _ R0 A Q0 F) as (m & M & B & C).
 destruct F as (F & _). destruct s as [[[j Hd] p] I].
 pose proof F as (-> & _ & -> & R).
 destruct (vend_mg k Hd q I true g m ltac:(lia) M B L
   (kend_law _ _ _ _ _ _ _ _ T R)) as (d & E & H & D).
 exists d. split;[exact E|]. split.
 - eapply vend_sk;[exact E|exact F|exact T].
 - eexists. split;[exact H|].
   assert (T1:keep k' X<=256*X) by (unfold keep;destruct (isV k');lia).
   unfold endM,endR in *. unfold keep in C.
   destruct k;[| |contradiction];cbn [isV] in *;
    [exact (lin3xs6_rel.end_marginF _ _ _ _ _ _ 64 _ R0 A U T1 ltac:(lia) D C)|
     exact (lin3xs6_rel.end_marginF _ _ _ _ _ _ 32 _ R0 A U T1 ltac:(lia) D C)].
Qed.
End lin3e714_step.
