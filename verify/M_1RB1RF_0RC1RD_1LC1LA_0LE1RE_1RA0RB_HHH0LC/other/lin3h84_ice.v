From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3c3_marker lin3d24_leftend lin3d25_comp lin3d25_train lin3d27_death lin3d38_level0 lin3e0_fastphi lin3e111_int lin3e126_foldz lin3e17_val lin3e23_body lin3e25_body lin3e35_kap lin3e50_btrain lin3e51_wake lin3e52_even lin3e707_cost lin3e707_train lin3e714_reserve lin3e714_step lin3e714_train lin3e740_end lin3e84_seq lin3e91_chain lin3e93_sweep lin3e96_ind lin3f10_guard lin3f43_vend lin3k_phi lin3r_round lin3r_rules lin3w_episodes lin3w_wipe.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e0_fastphi lin3e17_val lin3e35_kap lin3e91_chain lin3e111_int lin3e707_cost lin3e707_train lin3e714_reserve lin3e714_step lin3e714_train.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3f10_guard lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e714_step lin3e714_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d27_death lin3e17_val.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e0_fastphi lin3e35_kap lin3e96_ind lin3e91_chain lin3e707_train lin3f10_guard lin3e714_reserve lin3e707_cost lin3e126_foldz lin3e714_train lin3e93_sweep.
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
From L3 Require Import lin3e707_cost lin3e714_train lin3e714_step.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e740_end lin3e707_train lin3e707_cost lin3e111_int lin3e714_step lin3e714_train lin3f10_guard lin3e52_even lin3e126_foldz lin3f43_vend lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Lemma vend_shape q I g a :
 vendV (KE,[],q,I) g=Some a -> exists h I',a=(KE,[h],S q,I') /\ h<=1.
Proof.
 unfold vendV. intro H.
 repeat match type of H with (if ?c then _ else _)=_ => destruct c end;try discriminate;
 injection H as <-;eexists;eexists;(split;[reflexivity|lia]).
Qed.
Lemma vtrain_ice r P q1 p a :
 rOK r -> 128<=P -> p<=P -> 64<=q1 -> q1+p+3<=limit P ->
 margin r (p4 P) KE 0 q1 4 a ->
 exists d h I b',vobjZ a (ZV (dtsN (S p)) (N.of_nat (finishPay P)))=Some d /\
 d=(KE,[h],q1+p+2,I) /\ h<=1 /\ margin r (p4 P) KE 1 (q1+p+2) b' d.
Proof.
 intros R0 L LP Q Y F. pose proof R0 as [R1 _].
 pose proof (big_price P L) as B.
 destruct (bank_marker r (p4 P) KE 0 q1 4 a (6*LpF p) R1
   (small_cost P q1 L ltac:(unfold limit in Y;lia)) B Q ltac:(discriminate)
   F (N2Z.is_nonneg _) (proj2 (six_bound p P LP))) as (d0 & E & H).
 rewrite six_res in H.
 destruct (scale_six r P KE 0 p R1 L ltac:(discriminate) LP (S q1) d0 ltac:(lia) ltac:(lia) H)
   as (u & Train & Next).
 pose proof (small_cost P (S q1+p) L ltac:(unfold limit in Y;lia)) as C.
 assert (G:Z.of_N (N.of_nat (finishPay P))=p4 P) by (unfold finishPay;lia).
 destruct (vend_e r (p4 P) 0 (S q1+p) 2 u (N.of_nat (finishPay P)) R0 B ltac:(lia) ltac:(lia) Next)
    as (d & h' & q' & O & Good & Sz).
 destruct u as [[[ku Hu] qu] Iu]. destruct Next as [(-> & Len & -> & _) _].
 destruct Hu;[|discriminate Len].
 destruct (vend_shape _ _ _ _ O) as (h & I' & -> & Hh).
 destruct Good as [Fit Mar]. pose proof Fit as (_ & Lh & Lq & _). cbn [length] in Lh. subst h' q'.
 exists (KE,[h],S (S q1+p),I'),h,I'. eexists.
 replace (q1+p+2) with (S (S q1+p)) by lia.
 split;[|split;[reflexivity|split;[exact Hh|exact (conj Fit Mar)]]].
 cbn [vobjZ dtsN vtrain]. rewrite E,Train. exact O.
Qed.
Definition iceFar (q:nat) : side := trainR (lin3e51_wake.dts q) (lin3e50_btrain.Db *> const s0).
Lemma ice_walk X B w T :
 2<=X -> Forall (le 2) B ->
 ls (ls 0inf (B++lin3d24_leftend.KA)) [2;X] {{C}}> [S1;S0] *> [S0] *> [S0]^^w *> T -[tm]->+
 lin3d38_level0.Barr0 (lin3e23_body.retS B ([S0]^^(X-2) *> mk6 *> [S0]^^w *> T)).
Proof.
 intros HX HB.
 pose proof (lin3e52_even.walk_outX [2;X] B (repeat Tp (S w)) T
   ltac:(constructor;[lia|constructor;[lia|exact HB]]) eq_refl) as Wk.
 unfold lin3w_wipe.CHr in Wk. rewrite lin3w_episodes.rs_rep_nil in Wk.
 rewrite lin3e23_body.retS_app in Wk. cbn [lin3e23_body.retS repeat tl0] in Wk.
 rewrite lin3w_episodes.rs_rep_nil in Wk. exact Wk.
Qed.
Lemma Fin_train l : forall v, lin3e25_body.Fin v -> lin3e25_body.Fin (trainR l v).
Proof.
 induction l as [|h l IH];intros v F;[exact F|].
 cbn [trainR]. apply lin3e25_body.Fin_app. apply lin3e25_body.Fin_pow. exact (IH v F).
Qed.
Theorem ice_death n (a:N) q :
 (lin3e91_chain.thrD n<=Z.of_N a)%Z ->
 exists gd,
  (Z.of_nat gd=lin3e91_chain.gfar (S n) (lin3e96_ind.Fb0of n a)-4
     -lin3d25_comp.Uout (P0K (S (S n)+2))-lin3d27_death.Kd (P0K (S (S n)+2)))%Z /\
  lin3d38_level0.Barr0 (lin3e23_body.retS (map N.to_nat (lin3e84_seq.pinchK n))
     ([S0]^^(N.to_nat a) *> iceFar (S q))) -[tm]->+
  lin3e96_ind.DthAt (S n) (lin3e91_chain.Fb1R (S n)) false gd (iceFar (S q)).
Proof.
 intro Hreg.
 set (X:=trainR (lin3e51_wake.dts q) (lin3e50_btrain.Db *> const s0)).
 assert (HX:lin3e25_body.Fin X).
 { apply Fin_train. apply lin3e25_body.Fin_app. exact (lin3e25_body.Fin_den []). }
 assert (EX:iceFar (S q)=mk6 *> [S0]^^(6*Lp q) *> X) by reflexivity.
 rewrite EX.
 destruct (Nat.even n) eqn:En.
 - destruct (lin3e91_chain.pinch_death_e n a (6*Lp q) X Hreg HX En) as (gd & Eg & R).
   rewrite <-(lin3e96_ind.DthAt_Er (S n) _ gd _ (lin3e96_ind.evS_f n En)) in R.
   exists gd. split;[exact Eg|exact R].
 - assert (Ho:Nat.odd n=true) by (unfold Nat.odd;rewrite En;reflexivity).
   destruct (lin3e91_chain.pinch_death_o n a (6*Lp q) X Hreg HX Ho) as (gd & Eg & R).
   rewrite <-(lin3e96_ind.DthAt_Or (S n) _ gd _ (lin3e96_ind.evS_t n En)) in R.
   exists gd. split;[exact Eg|exact R].
Qed.
