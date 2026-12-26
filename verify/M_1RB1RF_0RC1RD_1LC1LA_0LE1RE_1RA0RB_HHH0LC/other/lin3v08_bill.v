From L3 Require lin3e104_cst lin3e212_merge lin3e220_branches lin3e220_merge lin3e701_range lin3f16_price lin3v04_base.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e20_zone lin3e27_merge lin3e35_kap lin3e38_sz lin3e38_lvl lin3e39_sz lin3e42_fast lin3e223_place lin3e722_cap lin3e722_gap lin3e105_skel lin3e221_blocks lin3e223_token lin3e92_inv lin3f14_gap lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
From L3 Require Import lin3e723_word lin3e131_tgw lin3e51_wakef lin3e213_pair lin3e220_choice lin3e93_sweep.
Local Open Scope Z_scope.
Lemma full_price_arith Y XX X P L xt w x bill h :
 2048*XX<=Y -> 0<X<=XX -> 3*L=4*X-1 -> 0<=P -> 12*P+4<=4*X ->
 4*Y<=xt-2<=32*Y -> (xt-2) mod 4=3 -> 0<=x<=8*X ->
 w=xt+2-32*L+12*P+4*x ->
 0<=bill<1024*XX -> bill mod 4=0 -> 0<=h<=1024*XX -> h mod 4=0 ->
 Y<=w-8-bill-h<=64*Y /\ (w-8-bill-h) mod 4=3.
Proof.
 intros U X0 EL P0 PA T1 T3 x0 Ew S0 S4 B0 B4.
 split;[lia|].
 pose proof (Z.div_mod (xt-2) 4 ltac:(lia)) as D1. rewrite T3 in D1.
 pose proof (Z.div_mod bill 4 ltac:(lia)) as D2. rewrite S4 in D2.
 pose proof (Z.div_mod h 4 ltac:(lia)) as D3. rewrite B4 in D3.
 replace (w-8-bill-h) with (3+((xt-2)/4-8*L+3*P+x-1-bill/4-h/4)*4) by lia.
 rewrite Z.mod_add by lia. reflexivity.
Qed.
Theorem full_price k j d X :
 (3<=k)%nat ->
 4*p4 (upperP k)<=Z.of_N X-2<=32*p4 (upperP k) -> (Z.of_N X-2) mod 4=3 ->
 enables k j d -> enables k (j+2) (S d) -> valOKh k (j+2) (2+S d) ->
 15*lin3e701_range.deficit k (j+2) (2+S d)<=352*4^Z.of_nat (PK k) ->
 let w:=lowerGap k j d X in let p:=(2*PK k+3)%nat in
 let cr:=N.of_nat (residueM k (j+2) (2+S d) w) in
 bchk p cr=true /\ p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k) /\
 rN (cr-bneed p)=3%nat.
Proof.
 intros K T T3 One Two V2 Def w p cr.
 pose proof (lin3f16_price.enabled_rem k j d K One) as X0. cbv zeta in X0.
 destruct (remT_range k K (j+2) (2+S d) ltac:(lia) (valOKh_exp k K _ _ V2) (proj2 Two)) as (A1 & _).
 pose proof (regA_PL k 0 K) as R. change (PL k 0) with (PK k) in R.
 pose proof (scale_four k K) as M.
 pose proof (proj1 R) as L. pose proof (proj1 (proj2 R)) as HC.
 pose proof (lin3e38_sz.A_big _ L) as A. pose proof (lin3e38_sz.L_A _ L) as EL.
 pose proof (lin3e38_sz.n_A _ L) as NA.
 destruct (lin3f16_price.word_cost (PK k) M) as (Cost & Digit).
 pose proof (paid_space (PK k) ltac:(destruct L;lia)) as Sp. rewrite p4_eq in Sp.
 change (Pnx (PK k)) with (upperP k) in Sp.
 pose proof (og_full _ R) as Og. cbv zeta in Og. pose proof (OGPE_R _ L) as Ope.
 assert (Pd:PEc (S (PK k)) (KR (PK k)) true mod 4=0) by (rewrite <-(PEf_eq _ R);unfold PEf;lia).
 assert (Md:exists z,Z.of_nat (PK k)=4*z).
 { apply Nat.mod_divide in M;[|lia]. destruct M as [z E]. exists (Z.of_nat z). lia. }
 pose proof (lin3v04_base.bill_ceiling (PK k) (lin3e104_cst.szPL k 0 K) (remT k (j+2) (2+S d)) Def) as Ceil.
 pose proof (lin3e39_sz.psiE0_R (PK k) L HC) as Ps.
 pose proof (lin3e39_sz.cOv_R (PK k) L HC) as Cv.
 replace (2*S (PK k)+2)%nat with (PEof (PK k)) in Ps,Cv by (unfold PEof;lia).
 rewrite Ps in Ceil.
 replace (Z.of_nat (PEof (PK k))) with (Z.of_nat (PK k)+Z.of_nat (PK k)+4) in Ceil by (unfold PEof;lia).
 rewrite !Z.pow_add_r in Ceil by lia. change (4^4) with 256 in Ceil.
 set (hh:=Z.of_N (bneed p)) in *.
 set (x:=remT k (j+2) (2+S d)) in *. set (a:=remT k j (2+d)) in *.
 set (Av:=4^Z.of_nat (PK k)) in *. set (E:=PEc (S (PK k)) (KR (PK k)) true) in *.
 set (O:=OGc (S (PK k)) (KR (PK k)) true) in *. set (L0:=Z.of_N (LpN (PK k))) in *.
 set (Y:=p4 (upperP k)) in *.
 set (bill:=128*Av*x+E+(14*Z.of_nat (PK k)+36)).
 assert (AX:0<Av<=Av*Av) by nia.
 assert (H0:0<=Av*x) by (apply Z.mul_nonneg_nonneg;lia).
 assert (B0:0<=bill<1024*(Av*Av)) by (unfold bill;lia).
 assert (B4:bill mod 4=0).
 { destruct Md as [z Md]. pose proof (Z.div_mod E 4 ltac:(lia)) as D1. rewrite Pd in D1.
   unfold bill. replace (128*Av*x+E+(14*Z.of_nat (PK k)+36)) with ((32*(Av*x)+E/4+14*z+9)*4) by lia.
   apply Z.mod_mul. lia. }
 assert (Y0:0<Y) by (unfold Y;rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
 assert (Ew:Z.of_nat w=Z.of_N X+2-32*L0+12*Z.of_nat (PK k)+4*a).
 { unfold w,lowerGap. fold L0 a. lia. }
 destruct (full_price_arith Y (Av*Av) Av (Z.of_nat (PK k)) L0 (Z.of_N X) _ a bill hh
   Sp AX EL ltac:(lia) NA T T3 X0 Ew B0 B4 Cost Digit) as (Q1 & Q2).
 assert (Ec:Z.of_N cr=Z.of_nat w-8-bill).
 { unfold cr,residueM,lin3e220_branches.remain,lin3e220_choice.signedM,lin3e220_merge.billM,lin3e212_merge.debit. change (lin3e213_pair.sizeM k) with (PEof (PK k)). rewrite Cv.
   fold x Av E. rewrite Ps. unfold bill. lia. }
 assert (Ev:Z.of_N (cr-bneed p)=Z.of_nat w-8-bill-hh) by (unfold hh;lia).
 split.
 { apply bchk_fz;[exact (child_length _ HC)|unfold p;lia|]. unfold hh in *. lia. }
 split;[rewrite Ev;exact Q1|].
 apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4.
 rewrite Ev. exact Q2.
Qed.
