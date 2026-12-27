(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_e25_far2 c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d44_to_e24_end_p1 e103_to_xv8_ftr e12_to_e17_bval e17_to_f74_low
 e48_to_e88_norm e51_to_e111_item e51_to_e93_frz.
From L3 Require lin3e108_l1s lin3e123_chk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e331_unit.
Import lin3b1_jump lin3b2_rle lin3d25_train lin3e20_zone lin3e0_fastphi lin3e108_l1 lin3e24_law lin3e51_vseg lin3e51_sweepv lin3e111_item lin3e123_chk
 lin3e17_val lin3e12_ret lin3d31_child lin3e9_inv.
Local Open Scope Z_scope. Local Open Scope nat_scope.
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
End lin3e331_unit.

Module lin3e331_pack.
Import lin3b2_rle lin3e20_zone lin3e35_kap lin3e108_l1s lin3e108_l1 lin3e111_item lin3e123_chk lin3e9_inv lin3e331_unit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint pack ka (pre:list N) (os:list obL) : option (list kob * list N) :=
 match os with
 | [] => Some ([],pre)
 | OFull (g,gs)::tail =>
   match pack ka gs tail with
   | Some (ks,post) => Some (packA pre (PK ka) g :: ks,post)
   | None => None end
 | OLean 0 _ _ _ _ :: _ => None
 | OLean (S k) j t g gs :: tail =>
   match pack ka gs tail with
   | Some (ks,post) => Some (packA (pre++fast_lean (S k) j t) (S k) g :: ks,post)
   | None => None end
 end.
Definition letters ks := map (fun x => XO (toS x)) ks.
Theorem pack_ok ka os : forall pre ks post R, pack ka pre os=Some (ks,post) ->
 trailR pre (den (runsL ka os R) 0inf) =
 itemsV (letters ks) (trailR post (den R 0inf)).
Proof.
 induction os as [|[[g gs]|[|k] j t g gs] os IH]; intros pre ks post R H;
 cbn [pack] in H; try discriminate.
 - injection H as <- <-. reflexivity.
 - destruct (pack ka gs os) as [[xs endgs]|] eqn:E; [|discriminate].
   injection H as <- <-. cbn [runsL fst snd].
   rewrite packed_unit by (unfold PK;lia). rewrite trailRuns_den,(IH _ _ _ R E). reflexivity.
 - destruct (pack ka gs os) as [[xs endgs]|] eqn:E; [|discriminate].
   injection H as <- <-. cbn [runsL]. unfold leanRuns.
   rewrite trailRuns_den,lean_fast,<-trailR_app.
   fold (runsA (S k) (Some g) (trailRuns gs (runsL ka os R))).
   rewrite packed_unit by lia. rewrite trailRuns_den,(IH _ _ _ R E). reflexivity.
Qed.
End lin3e331_pack.
