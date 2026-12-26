From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3r19_jump lin3e9_unit lin3e11_inv lin3e17_valb lin3e20_zone lin3e27_merge lin3e30_lv2.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e32_lv2 lin3e15_ucls lin3e34_tr lin3e41_tow lin3e103_asc lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e665_align lin3e672_lean lin3e695_turn lin3e767_cross.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR rowIn.
From L3 Require Import lin3e767_walk lin3e769_high lin3e769_merge.
Local Open Scope Z_scope.
Theorem one_walk d r u z g R :
 let P:=dP d in let rl:=rowPrice d r u in let h:=(u/2)%nat in
 viable d r -> durable d r u -> markedFrom d r u -> present d r u z ->
 oneBand P rl -> (4100<=g)%N -> MRof P rl<=Z.of_N g-4 ->
 walks P (rowIn d r u) [(passGaps d r u h++[sixGap P],Some g,None)] R
  [(passGaps d r (S u) h++fst (fst (spentSlot P rl g)),None,snd (spentSlot P rl g))] R.
Proof.
 intros P rl h V Long Dig Pres Band Hg Hroom X B. apply ascV_W. intros s n G Hs EX EG.
 pose proof (proj1 V) as D. pose proof (proj1 (proj2 V)) as Sz.
 assert (Er:(Z.of_N G-Z.of_N (bOf (S P) s))%Z=rowIn d r u) by (rewrite EG;fold P;ring).
 destruct (to_slot d r u z s n G V Long (proj1 (one_bounds _ _ Sz Band)) Pres Hs Er)
   as (Bs & s1 & n1 & HX & EBl & Due).
 destruct (one_merge d rl s1 n1 D Sz Band (Dig u h (le_n _) (le_n _)) Due)
   as (rhoE & nE & EM & OG & PEv).
 set (q:=S P). set (PE:=(2*q+2)%nat). set (A:=128*4^Z.of_nat P).
 set (K:=KR P). set (gs:=passGaps d r u h). set (L6:=sixGap P). set (cl:=dcl d).
 assert (Ep:PEof (dP d)=PE) by (unfold PEof,PE,q,P;lia).
 unfold MRof in Hroom. fold q PE A K in Hroom.
 rewrite Ep in EM,PEv. fold P q A K in OG,PEv. fold L6 cl in EM.
 destruct (mergeB_ok q s1 n1 _ _ PE rhoE nE 4100 0inf 0inf EM ltac:(clear; lia)) as (_ & HrE & _).
  pose proof (used_psi (FE PE tE) rhoE rhoE (or_introl eq_refl)
                ltac:(change (maxSN (FE PE tE)) with (LpN PE - 1)%N; clear - HrE; lia) ltac:(clear; lia)) as EU.
  rewrite N.sub_diag in EU.
  assert (Hroom' : (usedFN (FE PE tE) rhoE rhoE + N.of_nat (cOv PE) <= g - 4)%N).
  { revert Hroom EU PEv Hg. generalize (psi (FE PE tE) rhoE), (psi (FE PE tE) 0), (A * rl)%Z, (PEc q K true),
      (usedFN (FE PE tE) rhoE rhoE), (cOv PE). clear. intros. lia. }
  pose proof (ascR_merge P s n G (gs ++ [L6]) g [] Bs s1 n1 (L6 - ue cl) PE rhoE nE HX EM Hg Hroom') as HA.
  assert (EBl' : map Z.of_N (rev Bs) ++ [Z.of_N (5 + 3 * rhoE + nE)] =
                 X :: (map (fun x => K + 6 - 3 * x)%Z (map (valueAt d r u) (seq 0 h)) ++ [Z.of_N (5 + 3 * rhoE + nE)])).
  { rewrite EBl. unfold labels. rewrite EX,map_map. reflexivity. }
  destruct (newGs_vals Bs (5 + 3 * rhoE + nE)%N _ _ EBl') as [F1 F2].
  rewrite F2, map_app, map_map in HA. cbn [map] in HA.
  assert (EF : fst (newGs Bs (5 + 3 * rhoE + nE)%N) = Z.to_N X) by (rewrite <- F1, N2Z.id; reflexivity).
  rewrite EF in HA.
  assert (EMp : map (fun x : Z => Z.to_N (K + 6 - 3 * x - 2)) (map (valueAt d r u) (seq 0 h)) =
                map (fun x : Z => Z.to_N (K + 4 - 3 * x)) (map (valueAt d r u) (seq 0 h))).
  { apply map_ext. intro x. f_equal. lia. }
  rewrite EMp in HA.
  assert (E1 : Z.to_N (Z.of_N (5 + 3 * rhoE + nE) - 2) = Z.to_N ((A + 1) * rl + OGc q K true)).
  { f_equal. revert OG. generalize ((A + 1) * rl)%Z, (OGc q K true). clear. intros. lia. }
  assert (E2 : (g - 4 - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N =
               Z.to_N (Z.of_N g - 4 - (A * rl + PEc q K true - psi (FE PE tE) 0) - Z.of_nat (cOv PE))).
  { revert EU PEv Hroom'. generalize (psi (FE PE tE) rhoE), (psi (FE PE tE) 0), (A * rl)%Z, (PEc q K true),
      (usedFN (FE PE tE) rhoE rhoE), (cOv PE). clear. intros. lia. }
  rewrite E1, E2 in HA. unfold spentSlot,MRof. fold A q PE K. replace (Z.of_N g-4-(A*rl+PEc q K true-psi (FE PE tE) 0+Z.of_nat (cOv PE))) with (Z.of_N g-4-(A*rl+PEc q K true-psi (FE PE tE) 0)-Z.of_nat (cOv PE)) by ring.
  unfold passGaps,gapsOf,lin3e594_prefix.saved,ledger,tagged. replace (S u-1)%nat with u by lia. exact HA.
Qed.
