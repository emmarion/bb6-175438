From L3 Require lin3e0_fastphi lin3e108_end lin3e111_marg lin3e123_tg lin3e227_upper lin3e318_three lin3e38_sz lin3e41_tow lin3e573_order lin3e657_gap lin3e659_bound lin3e664_prefix lin3e665_align lin3e669_align lin3e707_cost lin3e714_train lin3e717_cap lin3e717_lean lin3e717_paid lin3e725_tag lin3e93_sweep lin3e9_unit lin3f27_link.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_unit lin3e38_sz lin3e41_tow lin3e111_marg lin3e123_tg lin3e227_upper lin3e573_order lin3e665_align lin3e714_train lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt p4 lin3e38_k2.kap2K.
From L3 Require Import lin3e0_fastphi lin3e108_end lin3e669_align lin3e657_gap lin3e659_bound lin3e664_prefix lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque wideMarker.
From L3 Require Import lin3e717_cap lin3e707_cost lin3e717_paid lin3e318_three lin3e717_lean lin3e725_tag lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e717_cap lin3e108_end lin3f27_link.
Local Open Scope Z_scope.
Local Opaque valueAt wideMarker p4.
Definition clearOK d r (u0:nat) := forall (u y:nat),
 let P:=dP d in let x:=valueAt d r u (wideMarker d r u) in
 (u0<=u)%nat -> (y<=lin3e714_train.limit P)%nat -> 64*BQ y<=x-tollL P \/ 64*BQ y<=tollL P-x.
Lemma old_value d r u j : plainRow d r -> rapid d -> (j<u)%nat ->
 0<=3*valueAt d r (u-1) j<=valueAt d r u j.
Proof.
 intros A (La & Ka & _) J. pose proof (proj1 A) as V.
 pose proof (floor_value d r (u-1) j V ltac:(lia)) as F.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj1 V))))) as Lo.
 pose proof (aged_mark d r (u-1) j (proj1 V) ltac:(lia)) as E.
 replace (S (u-1)) with u in E by lia. nia.
Qed.
Theorem lean_general d r u0 : plainRow d r -> rapid d -> (3<=u0)%nat -> leanOK d r u0.
Proof.
 intros A Rp U3 u y h P x D g U Y H.
 pose proof (proj1 A) as V. pose proof (proj1 (usable d r u V)) as B. fold h in B.
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (proj1 (proj2 V)) as L. change (RegSz P) in L.
 destruct (lean_cost P x _ L H (old_value d r u h A Rp ltac:(lia))) as (Positive & T & G).
 split;[exact T|].
 fold D in G,Positive. set (z:=valueAt d r (u-1) h) in *.
 assert (E:g=KR P+4-3*z-4*D-12).
 { unfold g,gapAt. change (Z.of_N (Z.to_N (KR P+4-3*z))-4*D-12=KR P+4-3*z-4*D-12).
   rewrite Z2N.id by exact Positive. reflexivity. }
 rewrite E. apply end_form.
 - pose proof (small_cost P y ltac:(pose proof (proj1 L);lia) Y). lia.
 - pose proof (plain_digit d r (u-1) h A ltac:(lia)) as Digit. fold z in Digit.
   pose proof (proj1 (proj2 A)) as P4. fold P in P4.
   pose proof (Nat.div_mod P 4 ltac:(lia)) as Pq. rewrite P4 in Pq.
   assert (R:KR P mod 4=0) by (rewrite (KR_R _ L);lia).
   lia.
Qed.
Theorem paid_general d r u0 : plainRow d r -> rapid d -> (3<=u0)%nat -> clearOK d r u0 ->
 paidOK d r u0 /\ midOK d r u0.
Proof.
 intros A Rp U3 Cl. pose proof (proj1 A) as V.
 pose proof (proj1 (proj2 V)) as L. pose proof (proj1 (proj2 A)) as P4.
 split.
 - intros u y h P x U J Y T.
   destruct (usable d r u V) as (B & _ & Bd). fold h in B,Bd.
   pose proof (Nat.Div0.mul_div_le u 2).
   pose proof (Cl u y U Y) as D. fold P in D. fold h in D. fold x in D. pose proof (BQ_ge y).
   apply end_form.
   + specialize (Bd (h-1)%nat ltac:(lia)).
     pose proof (old_value d r u (h-1) A Rp ltac:(lia)) as O.
     pose proof (mark_across d r u (h-1) (proj1 V) ltac:(lia)) as E.
     replace (S (h-1)) with h in E by lia. fold x in E.
     change (RegSz P) in L. fold P in Bd.
     rewrite (AP_R _ L) in Bd. pose proof (L_A P L).
     unfold tollL in *. rewrite (UK_R P L) in *. rewrite p4_eq. lia.
   + pose proof (plain_digit d r u h A ltac:(lia)) as E. fold x in E.
     fold P in P4. change (RegSz P) in L.
     pose proof (Nat.div_mod P 4 ltac:(lia)) as Pq. rewrite P4 in Pq.
     assert (F:tollL P mod 4=0) by (unfold tollL;rewrite (UK_R P L);lia). lia.
 - intros u y K h P x U Y E (J & G & _).
   pose proof (Cl u y U Y) as D. fold P in D. fold h in D. fold x in D. pose proof (BQ_ge y).
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6.
   change (0<=UKg K-(UKg P-x)) in G.
   rewrite (UKg_gen _ (proj1 J)),UKg_C in G. fold (tollL P) in G. lia.
Qed.
Theorem lean_triple d r u0 : plainRow d r -> rapid d -> (3<=u0)%nat -> clearOK d r u0 ->
 paidOK d r u0 /\ midOK d r u0 /\ leanOK d r u0.
Proof.
 intros A Rp U3 Cl. destruct (paid_general d r u0 A Rp U3 Cl) as [Hp Hm].
 exact (conj Hp (conj Hm (lean_general d r u0 A Rp U3))).
Qed.
