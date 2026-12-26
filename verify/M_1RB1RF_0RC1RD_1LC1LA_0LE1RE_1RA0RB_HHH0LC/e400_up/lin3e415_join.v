From L3 Require lin3e15_ucls lin3e20_zone lin3e261_last lin3e262_exact lin3e267_class lin3e267_law lin3e27_geo lin3e302_positive lin3e302_pure lin3e305_room lin3e38_lvk lin3e38_sz lin3e39_inst lin3e40_w4 lin3e40_x lin3e415_equation lin3e415_floor lin3e41_fin lin3e41_tow lin3e42_fast lin3e92_crossz lin3e9_inv.
From Coq Require Import Znumtheory Zpow_facts.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e41_tow lin3e20_zone lin3e9_inv.
Import ListNotations.
From L3 Require Import lin3e302_pure lin3e305_room lin3e262_exact lin3e261_last lin3e41_fin lin3e267_class lin3e267_law lin3e40_w4 lin3e42_fast lin3e92_crossz lin3e38_lvk lin3e15_ucls lin3e40_x lin3e38_sz lin3e415_floor lin3e415_equation lin3e302_positive.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma next_mod l k c h x :
 (2|l) -> (k+(l-1)*c) mod mZ h=0 -> c mod mZ h=c ->
 (mZ h|vL l k x) -> x mod mZ h=c.
Proof.
 intros [a A] E C V. pose proof (mZ_pos h) as P.
 apply div_mod_eq;[exact P| |exact C].
 apply (Gauss _ (l-1)).
 - replace ((l-1)*(x-c)) with (vL l k x-(k+(l-1)*c)) by (unfold vL;ring).
   apply Z.divide_sub_r;[exact V|apply Z.mod_divide;lia].
 - apply rel_prime_sym. apply rel_prime_Zpower_r;[lia|].
   apply bezout_rel_prime. subst l.
   apply Bezout_intro with (2*a-1) (a-a*a). ring.
Qed.
Local Opaque factor kapLv lamNext lin3e259_origin.income head_after balance_new.
Theorem link_issued d e u X :
 let l:=dlam d in let k:=dkap d in let P:=dP d in
 ChD d e -> RegA P -> 2<=l -> (2|dlam e) -> dc e mod mZ (dh e)=dc e ->
 dlo e<=4^Z.of_nat P -> k<=vL l k u -> 1<=vL l k u ->
 (mZ (dh e)|vL l k u) -> issued d u X -> 2<=X ->
 joins d e [head_after d u] (Z.to_N X-2)%N=true.
Proof.
 intros l k P (_ & D & K & R) A L Even C Low B V M H T.
 set (a:=balance_new d u X).
 pose proof (issued_weight d u X L H T) as Eq. cbv zeta in Eq. fold a l k P in Eq.
 pose proof (link_floor P l k u a A L B V Eq) as Bounds.
 assert (Y:vL (dlam e) (dkap e) a=factor P l*vL l k u).
 { rewrite D,K,<-kapLv_unf. exact Eq. }
 refine (joins_ok d e _ _ a D K (issued_shift d u X H T) eq_refl _).
 split;[apply (next_mod (dlam e) (dkap e));[exact Even|exact R|exact C|rewrite Y;apply Z.divide_mul_r;exact M]|].
 split;[lia|]. rewrite Y. apply Z.mul_nonneg_nonneg;[pose proof (factor_pos P l L);lia|lia].
Qed.
Local Transparent lamNext.
Lemma even_multiplier i : (2 | lamT i).
Proof.
 induction i as [|i [a H]].
 - exists 34158706688. reflexivity.
 - change (2|lamNext (lamT i)). unfold lamNext.
   exists (2*(a*muL (lamT i))^2). rewrite H. ring.
Qed.
Lemma fifth_low P : RegSz P -> Z.of_N (RloG ucf3A (Pnx P))<=4^Z.of_nat P.
Proof.
 intros (B & _). pose proof (p4_lin P ltac:(lia)).
 unfold RloG,Pnx. change (ub ucf3A) with 3%N. lia.
Qed.
Theorem fifth_link ka a b c j n w u X :
 let d:=d4K ka a b c in let e:=d5K ka j n w in
 (3<=ka)%nat -> 1<=u -> (mZ (ka+11)|vL (dlam d) (dkap d) u) ->
 issued d u X -> 2<=X -> joins d e [head_after d u] (Z.to_N X-2)%N=true.
Proof.
 intros d e K U M.
 pose proof (regA_PL ka 3 K) as R.
 assert (L:2<=dlam d) by exact (lamT_ge 2).
 assert (Y:0<=dkap d) by exact (kap_all ka 2 K).
 refine (link_issued d e u X (ch45_K ka a b c j n w K) R L (even_multiplier 3) _
   (fifth_low _ (proj1 R)) _ _ M).
 - change (residue ka (ka+11) 2 mod mZ (ka+11)=residue ka (ka+11) 2).
   unfold residue. apply Z.mod_mod. pose proof (mZ_pos (ka+11)). lia.
 - unfold vL. nia.
 - unfold vL. nia.
Qed.
