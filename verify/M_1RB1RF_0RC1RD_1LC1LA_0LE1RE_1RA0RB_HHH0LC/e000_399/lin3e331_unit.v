From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3d25_train.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e108_l1 lin3e24_law lin3e51_vseg lin3e51_sweepv lin3e111_item lin3e123_chk lin3e17_val lin3e12_ret lin3d31_child lin3e9_inv.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma markers gs r : trailR gs r = trainR (map N.to_nat gs) r.
Proof. induction gs; [reflexivity|]. cbn [trailR map trainR]. rewrite IHgs. reflexivity. Qed.
Definition unit_segs p := [SD 1 (p-1); SD 0 1].
Lemma unit_expand p : 1<=p -> expand (unit_segs p)=dtsN p.
Proof.
 intros H. rewrite dtsN_dseg. destruct p as [|p]; [lia|].
 unfold unit_segs. replace (S p-1) with p by lia. cbn [expand exps]. rewrite app_nil_r.
 clear H. induction p as [|p IH]; [reflexivity|].
 cbn [dsegN app] in IH |- *. rewrite IH. reflexivity.
Qed.
Lemma explicit_gaps gs : expand (map SG gs) = gs.
Proof. induction gs; [reflexivity|]. cbn [map expand exps app]. now rewrite IHgs. Qed.
Lemma combined a b : expand (a++b)=expand a++expand b.
Proof. induction a; [reflexivity|]. cbn [app expand]. now rewrite IHa,app_assoc. Qed.
Definition packA gs p g := KA (map SG gs ++ unit_segs p) g.
Lemma packed_unit gs p g R : 1<=p ->
 trailR gs (den (runsA p (Some g) R) 0inf) =
 itemsV [XO (toS (packA gs p g))] (den R 0inf).
Proof.
 intro H. unfold packA,runsA. cbn [itemsV toS objsV].
 rewrite markers,trRuns_den,endRuns_den,combined,explicit_gaps,unit_expand by exact H.
 rewrite map_app,lin3d31_child.trainR_app. now rewrite dts_train by exact H.
Qed.
Definition fast_lean (k j:nat) (t:N) :=
 map (fun i => (6*LpF (k+i))%N) (rev (seq 1 j)) ++ [(t-2)%N;(6*LpF k)%N].
Lemma lean_fast k j t : leanGs k j t = fast_lean k j t.
Proof.
 unfold leanGs,fast_lean,frB. rewrite <- map_rev,map_map. f_equal.
 - apply map_ext. intro i. rewrite LpF_eq,LpN_eq. lia.
 - f_equal. f_equal. rewrite LpF_eq,LpN_eq. lia.
Qed.
