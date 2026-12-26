(* lin3xw8_kmarg (lin3xw8, 2026-12-25): THE REGISTER MARGIN THROUGH THE K1 LADDER FOR ODD e.  lin3xw2_kmarg.k_word with the inner residue a parameter.
   k1_word : exit KV, digit 1 - h, q + 2p + 6 + h pairs, as for e = 3 mod 4, on every rung w <= p - 2 for odd e, and on w = p - 1 for e = 3 mod 4.
   THE BRANCH: at w = p - 1 with e = 1 mod 4 the first blank 3e + 20 has residue 3, the register enters the refrozen word on KE with residue 2, and the
   register library has no step for that (the machine law exists: lin3e133_frzb.frozen_tE_g2_law_hd / _nil).  Left open.
   Mentions rOK and margin (register base without a level cap).  Not a statement that the machine never halts. *)
From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3e107_sweep lin3e131_foldw.
From L3 Require lin3e0_fastphi lin3e707_train lin3e111_int lin3e136_gap lin3e216_room lin3k_phi lin3c2_phi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e107_skel lin3e82_word lin3e111_conv lin3e111_marg lin3e123_tg lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3v04_frozen lin3xs6_z_v04_frozen lin3v07_zero lin3xs6_z_v07_zero lin3v07_marg lin3xs6_z_v07_marg lin3w58_frzn lin3w58_desc lin3w58_marg lin3xs6_z_w58_marg.
From L3 Require lin3e126_foldz lin3xb8_zeron lin3xi3_marg lin3xs6_z_xi3_marg lin3xs6_rel lin3ya8_z_xs8_ladmarg lin3ya8_z_xb8_zeron.
From L3 Require Import lin3xs8_ladcell lin3xs8_ladfold lin3xw2_tail lin3xw2_fold lin3xw2_kfold lin3xw2_marg.
From L3 Require Import lin3xw2_kmarg lin3xw8_life lin3xw8_kfold lin3xw8_marg.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque BQ p4 vmk vtrain vend vfrzN lin3xi3_cell.vlow vfrzA.
Lemma k1_res p w g1 : k1B p w g1=true -> (rN (ladX p w g1)=1 \/ rN (ladX p w g1)=3) /\ ((ladE p w g1 mod 4=3)%N -> rN (ladX p w g1)=1) /\ rN (ladR p w g1)=0.
Proof.
 intro H. destruct (k1B_ok p w g1 H) as ((_ & Hp) & (_ & _ & B3) & _). destruct (k1Y_eq p w g1 H) as (PY & _).
 destruct (Lp_mod4 (p+1) ltac:(lia)) as (a & Ea). pose proof (LpN_eq (p+1)) as E1.
 assert (B4:(ladE p w g1 mod 2=1)%N) by (apply N2Nat.inj;rewrite N2Nat.inj_mod;exact B3).
 unfold rN,ladX,ladR. generalize dependent (ladE p w g1). intros e. intros.
 pose proof (N.div_mod e 2 ltac:(lia)) as D. rewrite B4 in D. set (d:=(e/2)%N) in *. clearbody d.
 pose proof (N.div_mod d 2 ltac:(lia)) as D2. pose proof (N.mod_lt d 2 ltac:(lia)) as D3.
 set (d0:=(d mod 2)%N) in *. set (d1:=(d/2)%N) in *. clearbody d0 d1. subst e. subst d.
 assert (Dd:d0=0%N \/ d0=1%N) by lia.
 assert (X1:d0=1%N -> ((3*(2*(2*d1+d0)+1)+20) mod 4=1)%N).
 { intros ->. replace (3*(2*(2*d1+1)+1)+20)%N with (1+(3*d1+7)*4)%N by lia. rewrite N.Div0.mod_add. reflexivity. }
 assert (X3:d0=0%N -> ((3*(2*(2*d1+d0)+1)+20) mod 4=3)%N).
 { intros ->. replace (3*(2*(2*d1+0)+1)+20)%N with (3+(3*d1+5)*4)%N by lia. rewrite N.Div0.mod_add. reflexivity. }
 split;[destruct Dd as [D0|D0];[right;rewrite (X3 D0)|left;rewrite (X1 D0)];reflexivity|]. split.
 - intro M. destruct Dd as [D0|D0];[|rewrite (X1 D0);reflexivity]. exfalso. subst d0.
   replace (2*(2*d1+0)+1)%N with (1+d1*4)%N in M by lia. rewrite N.Div0.add_mod,N.Div0.mod_mul in M. cbn in M. discriminate M.
 - assert (EQ:exists k,(6*LpN (p+1)-8*LpN w-2*(2*(2*d1+d0)+1)-20=k*4)%N).
   { destruct Dd as [-> | ->];[exists (6*N.of_nat a-2*LpN w-2*d1-4)%N|exists (6*N.of_nat a-2*LpN w-2*d1-5)%N];lia. }
   destruct EQ as (k & ->). rewrite N.Div0.mod_mul. reflexivity.
Qed.
Theorem k1_word r P p w h q c s g1 g2 : h<=1 -> (S w<p \/ (ladE p w g1 mod 4=3)%N) ->
 rOK r -> 128<=P -> p+1<=P -> 64<=q -> q+2*p+8<=limit P -> k1B p w g1=true -> (bnE (p+1)<=g2)%N ->
 (BQ q<=Z.of_N (kN p w g1))%Z -> (BQ (q+(p-w))<=Z.of_N (6*LpN w))%Z -> (BQ (q+h+p)<=Z.of_N (ladR p w g1))%Z ->
 (BQ (q+h+2*p+3)<=Z.of_N (g2-bnE (p+1))<=64*p4 P)%Z -> c=0 \/ c=2 \/ c=4 ->
 margin r (p4 P) K1 h q c s ->
 exists a,vk1R s p w g1 g2=Some a /\ margin r (p4 P) KV (1-h) (q+h+2*p+6) (rN (g2-bnE (p+1))) a.
Proof.
 intros Hx Br R0 L J Q U CB CG BZ Bx BR Bg Cc H. pose proof (big_price _ L) as X.
 destruct (k1B_ok p w g1 CB) as ((Hw & Hp) & (_ & HE & _) & _). destruct (k1_res p w g1 CB) as (RX & RX3 & RR). destruct (k1Y_eq p w g1 CB) as (PY & _).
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
 { unfold kN,c1. destruct (Nat.eqb (S w) p) eqn:Ew;[apply Nat.eqb_eq in Ew;destruct Br as [Br|Br];[lia|exact (RX3 Br)]|]. unfold rN. pose proof (LpN_m4 (p-1)) as LM. rewrite N.Div0.mul_mod,LM. reflexivity. }
 destruct (kfirst_k r _ h q c s (kN p w g1) c1 Hx R0 X Q BZ S1 RZ ltac:(unfold c1;destruct (Nat.eqb (S w) p);[left|right];reflexivity) Cc H) as (a & Ea & Ma).
 destruct (tail_wordR r P w h (S q) c1 a (kM p w g1) (ladX p w g1) (p-1-w) (ladR p w g1) (p+1) (g2-bnE (p+1))%N) as (t & Et & Mt);
  try assumption;try lia.
 - unfold kM,c1. destruct (Nat.eqb (S w) p) eqn:E;[left;apply Nat.eqb_eq in E;repeat split;lia|right;apply Nat.eqb_neq in E].
   replace (p-1-w-1) with (p-2-w) by lia. repeat split;try lia;exact RX.
 - replace (S q+(p-1-w)) with (q+(p-w)) by lia. exact Bx.
 - replace (S q+(p-1-w)+h+w) with (q+h+p) by lia. split;[exact BR|exact S4].
 - replace (S q+(p-1-w)+h+w+2+(p+1)) with (q+h+2*p+3) by lia. exact Bg.
 - exists t. split.
   + unfold vk1R. rewrite CB. apply N.leb_le in CG. rewrite CG. cbn [andb]. rewrite Ea. exact Et.
   + replace (S q+(p-1-w)+h+w+(p+1)+5) with (q+h+2*p+6) in Mt by lia. exact Mt.
Qed.
