From L3 Require lin3e20_zone lin3e221_loop lin3e41_tow lin3e584_row lin3e714_reserve lin3e82_word lin3e93_sweep lin3f10_guard lin3f40_pay lin3f77_gap lin3f78_pot lin3f79_pot.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e714_reserve.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3f10_guard lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3f10_guard lin3e714_reserve lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e137_cnt.cntA.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e137_cnt.cntA.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e584_row.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund.
From L3 Require Import lin3f40_pay lin3f77_gap.
Local Open Scope nat_scope.
Lemma p4_mono a b : a<=b -> (p4 a<=p4 b)%Z.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma p4_nine y : (p4 (y+9)=262144*p4 y)%Z.
Proof. replace (y+9) with (S (S (S (S (S (S (S (S (S y))))))))) by lia. rewrite !p4_next. lia. Qed.
Lemma phi_le k Hd q Iv : lin3e82_word.hok Hd=true -> (lin3f79_pot.Phi (k,Hd,q,Iv)<=131072*p4 q)%Z.
Proof.
 intro HH. unfold lin3f79_pot.Phi. cbn [lin3f79_pot.rho].
 assert (L:length Hd<=1) by (destruct Hd as [|a [|c t]];cbn [length];[lia|lia|discriminate HH]).
 assert (J:(if lin3e93_sweep.isV k then 0 else 2)<=2) by (destruct (lin3e93_sweep.isV k);lia).
 assert (E:(2^Z.of_nat (2*q+length Hd+(if lin3e93_sweep.isV k then 0 else 2))<=2^Z.of_nat (2*q+3))%Z) by (apply Z.pow_le_mono_r;lia).
 assert (F:(2^Z.of_nat (2*q+3)=8*p4 q)%Z).
 { rewrite p4_eq. replace (Z.of_nat (2*q+3)) with (2*Z.of_nat q+3)%Z by lia.
   rewrite Z.pow_add_r by lia. rewrite Z.pow_mul_r by lia.
   assert (A:(2^2=4)%Z) by (rewrite Z.pow_2_r;reflexivity).
   assert (B:(2^3=8)%Z) by (change 3%Z with (Z.succ 2);rewrite Z.pow_succ_r by lia;rewrite A;reflexivity).
   rewrite A,B. lia. }
 lia.
Qed.
Lemma len_between s e len W G r X kd hd y b :
 lin3e93_sweep.Rep s W G -> lin3f79_pot.Law s len e -> rOK r -> (0<=X)%Z -> margin r X kd hd y b e ->
 (Z.of_nat len<=p4 (y+9))%Z.
Proof.
 intros HR L R HX M. destruct (lin3f78_pot.iv_window r X kd hd y b e R HX M) as (Ey & HH & Lo & _).
 destruct s as [[[k0 H0] q0] I0]. destruct e as [[[k1 H1] q1] I1].
 destruct (lin3f79_pot.rep_up _ _ _ _ _ _ HR) as [_ UP].
 pose proof (lin3f79_pot.phi_ge (k0,H0,q0,I0)) as PG. cbn [lin3f79_pot.szS] in PG.
 cbn [lin3f78_pot.szOf lin3f78_pot.hdOf lin3f78_pot.ivOf] in Ey,HH,Lo. subst q1.
 pose proof (phi_le k1 H1 y I1 HH) as PL. unfold lin3f79_pot.Law in L. cbn [lin3f79_pot.ivS] in L.
 pose proof (p4_pos q0). pose proof (p4_pos y). rewrite p4_nine. lia.
Qed.
Definition lenAt n z (y len:nat) : Prop :=
 (Z.of_nat len<=p4 (y+7)+6*p4 (PEof (Pnx (dP (lin3e584_row.profile (level n) (S z+(level n-7-z)))))))%Z.
