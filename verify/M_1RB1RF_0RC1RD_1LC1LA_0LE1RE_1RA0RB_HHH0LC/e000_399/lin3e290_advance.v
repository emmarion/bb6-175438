From L3 Require lin3e223_place lin3e237_affine lin3e237_amount lin3e237_cycle lin3e257_budget lin3e257_div lin3e257_exit lin3e257_measured lin3e259_origin lin3e39_inst lin3e39_link lin3e41_cyc.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_link lin3e41_cyc lin3e257_exit lin3e257_budget.
Import ListNotations.
From L3 Require Import lin3e259_origin lin3e257_div lin3e39_inst lin3e257_measured lin3e237_cycle lin3e237_affine lin3e237_amount lin3e223_place.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e27_geo.lam2 lin3e38_k2.kap2K upperP lin3e9_unit.KR lin3e227_upper.tollL lin3e27_merge.OGc lin3e27_merge.PEc lin3e237_value.pc3 lin3e27_law.CD lin3e16_child.FF g3G rdG.
Lemma give_exact ka x : exists a, 15*(a-6)=give3 ka x.
Proof.
 unfold give3,EXG,Psi15G. cbv zeta.
 destruct (divisors (upperP ka)) as (b & c & B & C). rewrite B,C.
 match goal with
 | |- exists a, _ = 15*b-30*?f*?y+15*?w+15*c =>
    exists (6+b-2*f*y+w+c);ring
 end.
Qed.
Local Transparent upperP lin3e237_value.pc3 lin3e227_upper.tollL.
Local Opaque give3 next3 lam3 kap3K Sh0G phiG lin3e35_kap.PK lin3e20_zone.Pnx.
Theorem next_counter ka v e rs G u :
 linked0 (lowD ka v) e rs G u ->
 budget3 ka (last rs 0)=scG lam3 (kap3K ka) u.
Proof.
 intros (S0 & I0 & _).
 set (x:=last rs 0) in *.
 destruct (give_exact ka x) as [a E].
 change (lin3e237_affine.synced ka x (Z.of_N G)) in S0.
 change (15*u=signed3 ka x (Z.of_N G)) in I0.
 pose proof (signed_step ka x (Z.of_N G) a u S0 I0 E) as T.
 change (15*(a-2)+cost3 ka (next3 ka x)=15*(lam3*u+kap3K ka)) in T.
 unfold budget3,scG. apply exact_quotient;[lia|]. clear - E T. lia.
Qed.
Lemma zero_link d e rs G u :
 betweenD d e (rs,G,None,None) u ->
 rs<>[] /\ linked0 d e rs G u.
Proof.
 intros (xs & Y & H & N & L & V).
 destruct V as [E|(a & _ & _ & [E|(b & _ & _ & [E|(c & _ & _ & E)])])].
 - injection E as -> ->. exact (conj N L).
 - unfold plS in E. discriminate.
 - unfold mgS in E. discriminate.
 - unfold plS in E. discriminate.
Qed.
