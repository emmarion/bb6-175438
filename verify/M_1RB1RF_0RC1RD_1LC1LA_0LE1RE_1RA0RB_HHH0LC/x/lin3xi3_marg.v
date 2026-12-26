(* lin3xi3_marg: the collision law with its MARGIN: from KE (one head digit, residue 0) in front of fzB p 0^g1 fzB (p+1) 0^g2 to KV, one head digit, q + 2p + 7 pairs, the relative margin kept. *)
From L3 Require lin3c2_phi lin3b1_jump lin3e105_skel lin3e107_skel lin3e111_conv lin3e111_marg lin3e123_tg lin3e136_gap lin3e216_room lin3e714_reserve lin3e714_train lin3e82_word lin3e93_sweep lin3f10_guard lin3f14_frozen lin3k_phi lin3v04_frozen lin3v07_marg lin3v07_zero lin3w58_cell lin3w58_desc lin3w58_frzn lin3w58_tight lin3w58_marg lin3xi3_cell.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e82_word lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e107_skel lin3e111_marg lin3e111_conv lin3e123_tg lin3e714_reserve lin3e714_train lin3f10_guard lin3f14_frozen lin3k_phi lin3v04_frozen lin3v07_zero lin3v07_marg lin3w58_frzn lin3w58_desc lin3w58_cell lin3w58_marg lin3e93_sweep lin3xi3_cell.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ vmk vtrain vend.
Lemma low_mg hd q Iv p X0 m :
 2<=q -> Mg (KE,[hd],q,Iv) m -> (BQ q<=m)%Z -> (BQ q<=Z.of_N X0)%Z -> bres Iv=0 ->
 exists s',vlow (KE,[hd],q,Iv) p X0=Some s' /\
  (Mg s' (2*m-Z.of_N X0-40) /\ 2*zl s'=4*zl (KE,[hd],q,Iv))%Z.
Proof.
 intros Hq HM Hm Hh CO.
 destruct (mf0_bound q) as (V1 & V2).
 pose proof (p4S' q) as PS. pose proof (p4_pos q) as PP.
 unfold vlow. rewrite CO. cbn [Nat.eqb]. unfold lval. rewrite CO.
 generalize dependent (Z.of_N X0). intros room Hh.
 generalize dependent (mf0Z (Z.of_nat q)). intros v V1 V2.
 generalize dependent (BQ q). intros bq Hm Hh V2.
 cbn [Mg] in HM. destruct HM as [Hhd HM]. cbn [hv].
 destruct hd as [|[|hd]];[| |lia];fin_mg2.
Qed.
Lemma low_sk hd q Iv p X0 s' : 1<=q -> (X0 mod 4=1)%N -> vlow (KE,[hd],q,Iv) p X0=Some s' -> fits s' (KE,0,S q,1).
Proof.
 intros Hq M4 HV. unfold vlow in HV. destruct q as [|q];[lia|]. pose proof (p4S' q) as PS.
 pose proof (N.div_mod X0 4 ltac:(lia)) as D. rewrite M4 in D. generalize dependent (X0/4)%N. intros d D.
 destruct (Nat.eqb (bres Iv) 0) eqn:CO;[|discriminate]. apply Nat.eqb_eq in CO.
 ifs HV. apply Some_inj in HV. subst s'. unfold fits,bokP. cbn [length].
 (split;[reflexivity|]);(split;[reflexivity|]);(split;[reflexivity|]). left. split;[lia|].
 unfold bres in *. rewrite PS. subst X0. lia.
Qed.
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
 eexists. split;[exact H|]. unfold rOK,keep in *. cbn [isV] in *. nia.
Qed.
Lemma coll_res p g1 : collB p g1 = true -> (collX p g1 mod 4 = 1)%N /\ rN (collR p g1) = 0.
Proof.
 intro H. destruct (collB_ok p g1 H) as (Hp & (_ & _ & B3) & _). destruct (collY_eq p g1 H) as (PY & _).
 destruct (Lp_mod4 (p + 1) ltac:(lia)) as (a & Ea). pose proof (LpN_eq (p + 1)) as E1.
 assert (B4 : (collE p g1 mod 4 = 3)%N) by (apply N2Nat.inj; rewrite N2Nat.inj_mod; exact B3).
 unfold rN, collX, collR in *. generalize dependent (collE p g1). intros e. intros.
 pose proof (N.div_mod e 4 ltac:(lia)) as D. rewrite B4 in D. set (d := (e / 4)%N) in *. clearbody d.
 split; [replace (3 * e + 20)%N with (1 + (3 * d + 7) * 4)%N by lia; rewrite N.Div0.mod_add; reflexivity|].
 assert (EQ : exists k, (6 * LpN (p + 1) - 8 * LpN p - 2 * e - 20 = k * 4)%N).
 { exists (6 * N.of_nat a - 2 * LpN p - 2 * d - 5)%N. lia. }
 destruct EQ as (k & ->). rewrite N.Div0.mod_mul. reflexivity.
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
