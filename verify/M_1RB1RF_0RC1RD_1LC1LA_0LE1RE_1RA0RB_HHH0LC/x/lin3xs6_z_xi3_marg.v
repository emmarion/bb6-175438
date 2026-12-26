(* lin3xs6_z_xi3_marg: lin3xi3_marg WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xi3_marg. *)
From L3 Require lin3c2_phi lin3b1_jump lin3e105_skel lin3e107_skel lin3e111_conv lin3e111_marg lin3e123_tg lin3e136_gap lin3e216_room lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e82_word lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3k_phi lin3v04_frozen lin3xs6_z_v04_frozen lin3v07_marg lin3xs6_z_v07_marg lin3v07_zero lin3xs6_z_v07_zero lin3w58_cell lin3w58_desc lin3w58_frzn lin3w58_tight lin3w58_marg lin3xs6_z_w58_marg lin3xi3_cell.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e82_word lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e107_skel lin3e111_marg lin3e111_conv lin3e123_tg lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3k_phi lin3v04_frozen lin3xs6_z_v04_frozen lin3v07_zero lin3xs6_z_v07_zero lin3v07_marg lin3xs6_z_v07_marg lin3w58_frzn lin3w58_desc lin3w58_cell lin3w58_marg lin3xs6_z_w58_marg lin3e93_sweep lin3xi3_cell.
Import ListNotations.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3xi3_marg.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ vmk vtrain vend.
Lemma low_k r X q p s X0 :
 rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N X0)%Z -> (Z.of_N X0+40<=32*X)%Z -> (X0 mod 4=1)%N ->
 margin r X KE 1 q 0 s ->
 exists a,vlow s p X0=Some a /\ margin r X KE 0 (S q) 1 a.
Proof.
 intros R0 A Q L U M4 F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & Len & -> & R).
 assert (B0:bres I=0) by (unfold bokP in R;lia).
 destruct Hd as [|hd [|hd2 Hd]];try discriminate Len.
 destruct (low_mg hd q I p X0 m ltac:(lia) M B L B0) as (a & E & H & T).
 exists a. split;[exact E|]. split;[exact (low_sk hd q I p X0 a ltac:(lia) M4 E)|].
 eexists. split;[exact H|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Theorem coll_word r P p q s g1 g2 :
 rOK r -> 128<=P -> p+1<=P -> 66<=q -> q+2*p+6<=limit P -> collB p g1=true -> (bnE (p+1)<=g2)%N ->
 (BQ q<=Z.of_N (collX p g1))%Z ->
 (BQ (S q)<=Z.of_N (6*LpN p))%Z ->
 (BQ (S q+p)<=Z.of_N (collR p g1))%Z ->
 (BQ (S q+p+2+(p+1))<=Z.of_N (g2-bnE (p+1))<=64*p4 P)%Z ->
 margin r (p4 P) KE 1 q 0 s ->
 exists a,vcoll s p g1 g2=Some a /\ margin r (p4 P) KV 1 (q+2*p+7) (rN (g2-bnE (p+1))) a.
Proof.
 intros R0 L J Q U CB CG Gx Rm RR Gp H.
 pose proof (big_price _ L) as X.
 destruct (collB_ok p g1 CB) as (Hp & (_ & HE & _) & _). destruct (coll_res p g1 CB) as (RX & RY).
 assert (SZ:(Z.of_N (collX p g1)+40<=32*p4 P /\ Z.of_N (6*LpN p)+40<=32*p4 P /\ Z.of_N (collR p g1)<=64*p4 P)%Z).
 { pose proof (lin3e216_room.compare_p4 (p+1) P J) as M.
   assert (E2:(p4 (p+1)=3*Z.of_nat (Lp p)+1)%Z) by (replace (p+1) with (S p) by lia;apply lin3e136_gap.p4_Lp).
   assert (L3:Lp (p+1)=4*Lp p+1) by (replace (p+1) with (S p) by lia;reflexivity).
   pose proof (lin3c2_phi.Lp_ge5 p ltac:(lia)). pose proof (LpN_eq p). pose proof (LpN_eq (p+1)).
   unfold collX,collR in *. lia. }
 destruct SZ as (S1 & S2 & S4).
 destruct (low_k r (p4 P) q p s (collX p g1) R0 X ltac:(lia) Gx S1 RX H) as (b & Eb & Hb).
 assert (NC:nchk p (collY p g1)=true).
 { unfold nchk. apply andb_true_iff. split;[apply Nat.leb_le;lia|apply N.leb_le;unfold collY;lia]. }
 destruct (refrozen_k r _ 0 (S q) p b (collY p g1) R0 X ltac:(lia) Rm S2 NC Hb) as (e & Ee & He).
 cbn [Nat.eqb flipH] in He.
 destruct (units_from r P 1 (S q) 0 e p R0 L ltac:(lia) ltac:(lia) ltac:(lia) ltac:(left;reflexivity) He) as (d & Ed & Hd).
 destruct (end_false r _ 1 (S q+p) d (collR p g1) R0 X ltac:(lia) ltac:(split;[exact RR|exact S4]) Hd) as (u & Eu & Hu).
 rewrite RY in Hu.
 destruct (units_k r P 1 (S q+p+2) u (p+1) R0 L ltac:(lia) ltac:(lia) ltac:(lia) Hu) as (v & Ev & Hv).
 destruct (end_false_k r _ 1 (S q+p+2+(p+1)) v (g2-bnE (p+1))%N R0 X ltac:(lia) Gp Hv) as (t & Et & Ht).
 exists t. split.
 - unfold vcoll. rewrite CB. apply N.leb_le in CG. rewrite CG. cbn [andb]. rewrite Eb,Ee,Ed,Eu,Ev. exact Et.
 - replace (q+2*p+7) with (S q+p+2+(p+1)+3) by lia. exact Ht.
Qed.
