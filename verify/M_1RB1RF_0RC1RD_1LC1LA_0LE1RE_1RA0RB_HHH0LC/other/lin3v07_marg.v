From BusyCoq Require BB62 Helper.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e0_fastphi lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_sweep lin3e107_cfold lin3e111_int lin3e111_marg lin3e123_tg lin3e707_train lin3e714_reserve lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
From L3 Require Import lin3e126_foldz lin3e131_foldw lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ vfrzX vmk vend.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque vfrzW frz1F.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque p4 vtrain BQ.
Local Transparent vtrain.
From L3 Require Import lin3e111_marg lin3e123_tg lin3f10_guard lin3f14_frozen lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent vfrzW.
From L3 Require Import lin3e82_word lin3e126_foldz lin3e111_conv lin3e758_cash lin3e758_atom lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice lin3e683_rank lin3i03_meter lin3v07_cell lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent vfrzW.
Local Transparent BQ.
Lemma mk2_bound q : 2<=q ->
 (0<=mk2Z (2*Z.of_nat q) (Z.of_nat q) /\ 0<=mk2Z (2*Z.of_nat q+1) (Z.of_nat q) /\
  4*(mk2Z (2*Z.of_nat q) (Z.of_nat q)+1)+32*Z.of_nat q+46<=BQ q /\
  4*(mk2Z (2*Z.of_nat q+1) (Z.of_nat q)+1)+32*Z.of_nat q+46<=BQ q)%Z.
Proof.
 intro H. unfold BQ. cbv zeta. polys q.
 set (z:=Z.of_nat q) in *. assert (Z2:(2<=z)%Z) by (unfold z;lia).
 set (a:=(z*z)%Z). set (b:=(a*z)%Z). set (c:=(b*z)%Z).
 assert (A:(2*z<=a)%Z) by (unfold a;nia). assert (B:(2*a<=b)%Z) by (unfold b;nia).
 assert (C:(2*b<=c)%Z) by (unfold c;nia).
 assert (M:(64*c<=mvnZ (2*z) z)%Z).
 { replace (mvnZ (2*z) z) with (64*c+192*b+240*a+148*z+34)%Z
     by (unfold mvnZ,c,b,a;ring). lia. }
 assert (E1:(mk2Z (2*z) z=32*b+120*a+204*z+184)%Z) by (unfold mk2Z,b,a;ring).
 assert (E2:(mk2Z (2*z+1) z=32*b+152*a+296*z+290)%Z) by (unfold mk2Z,b,a;ring).
 rewrite E1,E2. repeat split;lia.
Qed.
Lemma frz2F_mg Hd q Iv pm m :
 2<=q -> Mg (K1,Hd,q,Iv) m -> (BQ q<=m)%Z -> (BQ q<=Z.of_N (6*LpN pm))%Z ->
 exists s',frz2F Hd q Iv pm=Some s' /\
  (Mg s' (4*m-Z.of_N (6*LpN pm)-40) /\ zl s'=4*zl (K1,Hd,q,Iv))%Z.
Proof.
 intros Hq HM Hm Hh.
 destruct (mk2_bound q Hq) as (V1 & V3 & V2 & V4).
 pose proof (p4S' q) as PS. pose proof (p4_pos q) as PP.
 assert (BL:bres Iv<4) by (unfold bres;lia).
 unfold frz2F. unfold lval. generalize dependent (Z.of_N (6*LpN pm)). intros room Hh.
 generalize dependent (mk2Z (2*Z.of_nat q) (Z.of_nat q)).
 generalize dependent (mk2Z (2*Z.of_nat q+1) (Z.of_nat q)). intros v2 V3 V4 v1 V1 V2.
 generalize dependent (BQ q). intros bq Hm Hh V4 V2.
 destruct Hd as [|hd [|hd2 Hd]];cbn [Mg] in HM;[| |contradiction].
 - cbn [hv]. destruct HM as [HM|HM];fin_mg2.
 - destruct HM as [Hhd HM]. cbn [hv]. destruct hd as [|[|hd]];[| |lia];fin_mg2.
Qed.
Lemma frz2F_sk Hd q Iv pm s' : frz2F Hd q Iv pm=Some s' -> hok Hd=true ->
 fits s' (KE,length Hd,S q,1).
Proof.
 intros HV HH. unfold frz2F in HV. pose proof (LpN_m4 pm) as LM.
 destruct Hd as [|hd [|hd2 Hd]];[| |discriminate HH];ifs HV;apply Some_inj in HV;subst s';
  unfold fits,bokP;cbn [length];
  (split;[reflexivity|]);(split;[reflexivity|]);(split;[reflexivity|]);left;(split;[lia|]);
  unfold bres in *;generalize dependent (p4 q);generalize dependent (LpN pm);intros;lia.
Qed.
Local Opaque BQ.
Lemma even_k r X h q p s g c :
 rOK r -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N (6*LpN (p-1)))%Z -> (Z.of_N (6*LpN (p-1))+40<=32*X)%Z ->
 bchkG p g=true -> c=0 \/ c=2 \/ c=4 -> margin r X K1 h q c s ->
 exists a,vfrzE s p g=Some a /\ margin r X KE h (S q) 1 a.
Proof.
 intros R0 A Q L U G Cc F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & Len & -> & R).
 assert (BL:bres I<4) by (unfold bres;lia).
 assert (B02:Nat.even (bres I)=true).
 { unfold bokP in R. destruct (bres I) as [|[|[|[|b]]]];try reflexivity;exfalso;lia. }
 destruct (frz2F_mg Hd q I (p-1) m ltac:(lia) M B L) as (a & E & H & T).
 assert (HH:hok Hd=true).
 { destruct Hd as [|hd [|hd2 Hd]];cbn [Mg] in M;[reflexivity| |contradiction].
   cbn [hok]. apply Nat.leb_le. lia. }
 exists a. unfold vfrzE. rewrite B02,G. split;[exact E|]. split.
 - pose proof (frz2F_sk _ _ _ _ _ E HH) as Fi. rewrite Len in Fi. exact Fi.
 - eexists. split;[exact H|]. unfold rOK,keep in *. cbn [isV] in *. nia.
Qed.
Lemma units_one r P h q s p :
 rOK r -> 128<=P -> p<=P -> 64<=q -> q+p<=limit P ->
 margin r (p4 P) KE h q 1 s ->
 exists d,vtrain s (dtsN p)=Some d /\ margin r (p4 P) KE h (q+p) (if Nat.eqb p 0 then 1 else 2) d.
Proof.
 intros R0 L J Q U F. destruct p as [|p].
 { exists s. split;[reflexivity|]. rewrite Nat.add_0_r. exact F. }
 assert (G:(mkGc KE 1 q<=Z.of_N (6*LpF p))%Z) by exact (N2Z.is_nonneg _).
 destruct (marker_r r (p4 P) KE h q 1 s (6*LpF p)%N R0 (big_price _ L) Q
   ltac:(discriminate) F G (proj2 (six_bound p P ltac:(lia)))) as (u & E & H).
 rewrite six_res in H. replace (q+S p) with (S q+p) by lia.
 cbn [vtrain dtsN Nat.eqb]. rewrite E.
 exact (scale_six r P KE h p ltac:(unfold rOK in R0;lia) L ltac:(discriminate) ltac:(lia) (S q) u ltac:(lia) ltac:(lia) H).
Qed.
Definition vshort (s:sst) (p:nat) (g:N) : option sst :=
 match vfrzE s p g with
 | Some u => match vtrain u (dtsN (p-1)) with
             | Some v => vend v false (g-bneedG p)
             | None => None end
 | None => None end.
Theorem short_word r P p h q c s g :
 rOK r -> 128<=P -> 3<=p<=P -> 66<=q -> q+p+1<=limit P ->
 (BQ q<=Z.of_N (6*LpN (p-1)))%Z -> (Z.of_N (6*LpN (p-1))+40<=32*p4 P)%Z -> bchkG p g=true ->
 (BQ (q+p)<=Z.of_N (g-bneedG p)<=64*p4 P)%Z ->
 c=0 \/ c=2 \/ c=4 -> margin r (p4 P) K1 h q c s ->
 exists a,vshort s p g=Some a /\ margin r (p4 P) K1 h (q+p+2) (rN (g-bneedG p)) a.
Proof.
 intros R0 L J Q U Rm Sc G Gp Cc H.
 pose proof (big_price _ L) as X.
 destruct (even_k r _ h q p s g c R0 X ltac:(lia) Rm Sc G Cc H) as (a & Eq & Next).
 destruct (units_one r P h (S q) a (p-1) R0 L ltac:(lia) ltac:(lia) ltac:(lia) Next) as (d & V & Last).
 replace (Nat.eqb (p-1) 0) with false in Last by (symmetry;apply Nat.eqb_neq;lia).
 replace (S q+(p-1)) with (q+p) in Last by lia.
 destruct (end_false r _ h (q+p) d (g-bneedG p)%N R0 X ltac:(lia) Gp Last) as (y & O & End).
 exists y. split;[|exact End]. unfold vshort. rewrite Eq,V. exact O.
Qed.
Theorem short_motion s p g a : vshort s p g=Some a ->
 StepM s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof.
 unfold vshort. intro H.
 destruct (vfrzE s p g) as [u|] eqn:E1;[|discriminate].
 destruct (vtrain u (dtsN (p-1))) as [v|] eqn:E2;[|discriminate].
 assert (OK:StepOKC s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a).
 { pose proof (StepOKC_trans u _ _ v _ _ a (vtrainC_ok (dtsN (p-1)) u v E2) (vendC_ok v false (g-bneedG p) a H)) as B.
   intros W G HR l n r. destruct (vfrzE_ok s p g u E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
   destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2). exists W2,G2,n2. split;[exact HR2|]. split.
   - eapply evstep_trans;[exact R1|exact R2].
   - rewrite fbL_len in Q1. change (length (endc false)) with 14 in Q2. lia. }
 split;[exact OK|]. intro A.
 assert (U:valid u).
 { destruct A as (W & G & R). destruct (vfrzE_ok s p g u E1 W G R 0inf 0 0inf)
   as (X & Y & n & Rep0 & _). exists X,Y. exact Rep0. }
 pose proof (train_rank _ _ _ E2) as T. rewrite dtsN_length in T.
 pose proof (end_rank _ _ _ _ H) as ER.
 assert (WK:rank s<=rank u<=rank s+2 /\ canStart s /\ 3<=p).
 { clear -E1. destruct s as [[[k hd] q] I]. unfold vfrzE in E1. destruct k;try discriminate E1.
   destruct (Nat.even (bres I));[|discriminate]. destruct (bchkG p g) eqn:CB;[|discriminate].
   destruct (bchkG_ok p g CB) as (P3 & _). unfold frz2F in E1. split;[|split;[|exact P3]].
   - destruct hd as [|x [|y hd]];price_branches E1.
   - destruct hd as [|x [|y hd]];lower_cases E1. }
 destruct WK as (WK & FL & P3).
 pose proof (word_price (K1,[],0,(-2)%Z) p g) as WP.
 change (bnW (K1,[],0,(-2)%Z) p) with (bneedG p) in WP.
 exact (frozen_cost s p (g-bneedG p)%N _ v a A FL ltac:(lia) ltac:(lia)
   ltac:(lia) (end_atom _ _ _ _ (train_paid _ _ _ U E2) H) WP).
Qed.
