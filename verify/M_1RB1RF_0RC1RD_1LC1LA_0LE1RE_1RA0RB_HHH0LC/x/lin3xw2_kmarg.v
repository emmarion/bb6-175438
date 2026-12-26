From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3e107_sweep lin3e131_foldw.
From L3 Require lin3e0_fastphi lin3e707_train lin3e111_int lin3e136_gap lin3e216_room lin3k_phi lin3c2_phi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e107_skel lin3e82_word lin3e111_conv lin3e111_marg lin3e123_tg lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3v04_frozen lin3xs6_z_v04_frozen lin3v07_zero lin3xs6_z_v07_zero lin3v07_marg lin3xs6_z_v07_marg lin3w58_frzn lin3w58_desc lin3w58_marg lin3xs6_z_w58_marg.
From L3 Require lin3e126_foldz lin3xb8_zeron lin3xi3_marg lin3xs6_z_xi3_marg lin3xs6_rel lin3ya8_z_xs8_ladmarg lin3ya8_z_xb8_zeron.
From L3 Require Import lin3xs8_ladcell lin3xs8_ladfold lin3xw2_tail lin3xw2_fold lin3xw2_kfold lin3xw2_marg.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque BQ p4 vmk vtrain vend vfrzN lin3xi3_cell.vlow vfrzA.
Local Notation mk2Z := lin3e126_foldz.mk2Z.
(* lin3xw2_kmarg: the register margin through the K1 ladder of lin3xw2_kfold, on EVERY rung w <= p - 1 and for both head digits h.
   Exit KV, digit 1 - h, q + 2p + 6 + h pairs, residue of the gap behind the older word: the same on every rung.  Mentions rOK and margin (register base without a level cap). *)
Lemma fz2_mg Hd q Iv X0 m :
 2<=q -> Mg (K1,Hd,q,Iv) m -> (BQ q<=m)%Z -> (BQ q<=Z.of_N X0)%Z ->
 exists s',fz2 Hd q Iv X0=Some s' /\ (Mg s' (4*m-Z.of_N X0-40) /\ zl s'=4*zl (K1,Hd,q,Iv))%Z.
Proof.
 intros Hq HM Hm Hh.
 destruct (mk2_bound q Hq) as (V1 & V3 & V2 & V4).
 pose proof (p4S' q) as PS. pose proof (p4_pos q) as PP.
 assert (BL:bres Iv<4) by (unfold bres;lia).
 unfold fz2. cbv zeta. unfold lval. generalize dependent (Z.of_N X0). intros room Hh.
 generalize dependent (mk2Z (2*Z.of_nat q) (Z.of_nat q)).
 generalize dependent (mk2Z (2*Z.of_nat q+1) (Z.of_nat q)). intros v2 V3 V4 v1 V1 V2.
 generalize dependent (BQ q). intros bq Hm Hh V4 V2.
 destruct Hd as [|hd [|hd2 Hd]];cbn [Mg] in HM;[| |contradiction].
 - cbn [hv]. destruct HM as [HM|HM];fin_mg2.
 - destruct HM as [Hhd HM]. cbn [hv]. destruct hd as [|[|hd]];[| |lia];fin_mg2.
Qed.
Lemma kfirst_k r X h q c s X0 c1 : h<=1 -> rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N X0)%Z -> (Z.of_N X0+40<=32*X)%Z ->
 rN X0=S c1 -> c1=0 \/ c1=1 -> c=0 \/ c=2 \/ c=4 -> margin r X K1 h q c s ->
 exists a,vfk s X0=Some a /\ margin r X KE h (S q) c1 a.
Proof.
 intros H1 R0 A Q L U RX C1 Cc F. destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I]. pose proof F as (-> & Len & -> & R).
 assert (BL:bres I<4) by (unfold bres;lia).
 assert (B02:Nat.even (bres I)=true) by (unfold bokP in R;destruct (bres I) as [|[|[|[|b]]]];try reflexivity;exfalso;lia).
 destruct (fz2_mg Hd q I X0 m ltac:(lia) M B L) as (a & E & HM & HT). exists a. unfold vfk. rewrite B02. split;[exact E|]. split.
 - assert (Br:bres (4*I+2-(Z.of_N X0-3))=c1).
   { unfold bres. pose proof RX as RY. unfold rN in RY. assert (Rz:(Z.of_N X0 mod 4=Z.of_nat (S c1))%Z) by (change 4%Z with (Z.of_N 4);rewrite <-N2Z.inj_mod;lia).
     pose proof (Z.div_mod (Z.of_N X0) 4 ltac:(lia)) as DM. rewrite Rz in DM.
     replace (-(4*I+2-(Z.of_N X0-3)))%Z with (Z.of_nat c1+(Z.of_N X0/4-I-1)*4)%Z by lia. rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia. }
   unfold fz2 in E. cbv zeta in E. unfold fits,bokP.
   destruct Hd as [|hd [|hd2 Hd]];cbn [length] in Len;[| |lia];lin3e105_skel.ifs E;apply Some_inj in E;subst a;cbn [length];
    (split;[reflexivity|]);(split;[lia|]);(split;[reflexivity|]);left;(split;[lia|exact Br]).
 - eexists. split;[exact HM|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma k_res p w g1 : kB p w g1=true -> rN (ladX p w g1)=1 /\ rN (ladR p w g1)=0.
Proof.
 intro H. destruct (kB_ok p w g1 H) as ((_ & Hp) & (_ & _ & B3) & _). destruct (kY_eq p w g1 H) as (PY & _).
 destruct (Lp_mod4 (p+1) ltac:(lia)) as (a & Ea). pose proof (LpN_eq (p+1)) as E1.
 assert (B4:(ladE p w g1 mod 4=3)%N) by (apply N2Nat.inj;rewrite N2Nat.inj_mod;exact B3).
 unfold rN,ladX,ladR. generalize dependent (ladE p w g1). intros e. intros.
 pose proof (N.div_mod e 4 ltac:(lia)) as D. rewrite B4 in D. set (d:=(e/4)%N) in *. clearbody d.
 split;[replace (3*e+20)%N with (1+(3*d+7)*4)%N by lia;rewrite N.Div0.mod_add;reflexivity|].
 assert (EQ:exists k,(6*LpN (p+1)-8*LpN w-2*e-20=k*4)%N) by (exists (6*N.of_nat a-2*LpN w-2*d-5)%N;lia).
 destruct EQ as (k & ->). rewrite N.Div0.mod_mul. reflexivity.
Qed.
Theorem k_word r P p w h q c s g1 g2 : h<=1 ->
 rOK r -> 128<=P -> p+1<=P -> 64<=q -> q+2*p+8<=limit P -> kB p w g1=true -> (bnE (p+1)<=g2)%N ->
 (BQ q<=Z.of_N (kN p w g1))%Z -> (BQ (q+(p-w))<=Z.of_N (6*LpN w))%Z -> (BQ (q+h+p)<=Z.of_N (ladR p w g1))%Z ->
 (BQ (q+h+2*p+3)<=Z.of_N (g2-bnE (p+1))<=64*p4 P)%Z -> c=0 \/ c=2 \/ c=4 ->
 margin r (p4 P) K1 h q c s ->
 exists a,vk1 s p w g1 g2=Some a /\ margin r (p4 P) KV (1-h) (q+h+2*p+6) (rN (g2-bnE (p+1))) a.
Proof.
 intros Hx R0 L J Q U CB CG BZ Bx BR Bg Cc H. pose proof (big_price _ L) as X.
 destruct (kB_ok p w g1 CB) as ((Hw & Hp) & (_ & HE & _) & _). destruct (k_res p w g1 CB) as (RX & RR). destruct (kY_eq p w g1 CB) as (PY & _).
 assert (SZ:(Z.of_N (kN p w g1)+40<=32*p4 P /\ Z.of_N (ladX p w g1)<=64*p4 P /\ Z.of_N (6*LpN w)+40<=32*p4 P /\ Z.of_N (ladR p w g1)<=64*p4 P)%Z).
 { pose proof (lin3e216_room.compare_p4 (p+1) P J) as M.
   assert (E2:(p4 (p+1)=3*Z.of_nat (lin3k_phi.Lp p)+1)%Z) by (replace (p+1) with (S p) by lia;apply lin3e136_gap.p4_Lp).
   assert (L3:lin3k_phi.Lp (p+1)=4*lin3k_phi.Lp p+1) by (replace (p+1) with (S p) by lia;reflexivity).
   assert (L4:lin3k_phi.Lp p=4*lin3k_phi.Lp (p-1)+1) by (replace p with (S (p-1)) at 1 by lia;reflexivity).
   destruct (deep_L w (p-1-w)) as (l3 & Lw1 & Lw2). replace (w+(p-1-w)) with (p-1) in Lw1 by lia.
   pose proof (LpN_eq (p-1)). pose proof (LpN_eq (p+1)). pose proof (LpN_eq w). pose proof (lin3c2_phi.Lp_ge5 p ltac:(lia)).
   unfold kN. destruct (Nat.eqb (S w) p);unfold ladX,ladR in *;lia. }
 destruct SZ as (S1 & S2 & S3 & S4).
 set (c1:=if Nat.eqb (S w) p then 0 else 1).
 assert (RZ:rN (kN p w g1)=S c1).
 { unfold kN,c1. destruct (Nat.eqb (S w) p);[exact RX|]. unfold rN. pose proof (LpN_m4 (p-1)) as LM. rewrite N.Div0.mul_mod,LM. reflexivity. }
 destruct (kfirst_k r _ h q c s (kN p w g1) c1 Hx R0 X Q BZ S1 RZ ltac:(unfold c1;destruct (Nat.eqb (S w) p);[left|right];reflexivity) Cc H) as (a & Ea & Ma).
 destruct (tail_word r P w h (S q) c1 a (kM p w g1) (ladX p w g1) (p-1-w) (ladR p w g1) (p+1) (g2-bnE (p+1))%N) as (t & Et & Mt);
  try assumption;try lia.
 - unfold kM,c1. destruct (Nat.eqb (S w) p) eqn:E;[left;apply Nat.eqb_eq in E;repeat split;lia|right;apply Nat.eqb_neq in E].
   replace (p-1-w-1) with (p-2-w) by lia. repeat split;try lia;exact RX.
 - replace (S q+(p-1-w)) with (q+(p-w)) by lia. exact Bx.
 - replace (S q+(p-1-w)+h+w) with (q+h+p) by lia. split;[exact BR|exact S4].
 - replace (S q+(p-1-w)+h+w+2+(p+1)) with (q+h+2*p+3) by lia. exact Bg.
 - exists t. split.
   + unfold vk1. rewrite CB. apply N.leb_le in CG. rewrite CG. cbn [andb]. rewrite Ea. exact Et.
   + replace (S q+(p-1-w)+h+w+(p+1)+5) with (q+h+2*p+6) in Mt by lia. exact Mt.
Qed.
