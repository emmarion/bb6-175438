From BusyCoq Require BB62.
From L3 Require lin3e4_loc lin3e4_memo lin3m3_beven lin3m3_ovf lin3m3_reent lin3r17_abs lin3r3_macro lin3r4_loc lin3r4_win lin3s11_abs lin3s11_chain lin3s11_frame lin3s11_sim lin3s12_sim lin3s12_sweep lin3s13_fdacc lin3s13_konst lin3s13_ms48 lin3s13_reent lin3s13_resume lin3s14_chain lin3s14_fb lin3s14_lmove lin3s14_rfdesc lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep lin3s15_lift lin3s16_abs lin3s16_ctrain lin3s2_ax lin3s2_f1 lin3s2_frame lin3s2_level0 lin3s2_train lin3s3_contact lin3s3_ret lin3s3_vdesc lin3s3_walk lin3s4_aend lin3s4_contact0 lin3s4_guard lin3s4_ident lin3s4_ret2 lin3s4_traing lin3s5_absorb lin3s5_child lin3s5_resume lin3s5_vdesc lin3s6_dd lin3s6_guard lin3s6_kd lin3s8_absorb lin3s9_chain lin3s9_child lin3s9_flev scout1_wlift.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3b2_sim lin3e0_sim lin3s4_sim lin3s10_lm lin3s11_tape lin3s14_ltape lin3s14_sim lin3s14_rsim lin3s15_sim lin3s16_sim lin3s18_vdesc lin3s19_end lin3s20_front lin3s20_junc lin3s21_fold lin3s22_ident lin3s22_once.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint parseToksS (LL : list run) : list N * list run :=
  match LL with
  | (S0, o) :: (S1, t) :: L' =>
    if (N.eqb o 1 && N.leb 2 t)%bool then let '(Tk, Lr) := parseToksS L' in (t :: Tk, Lr) else ([], LL)
  | _ => ([], LL)
  end.
Fixpoint parseTopS (LL : list run) : option (list N) :=
  if runs_eqb LL lin3s3_ret.KAR then Some [] else
  match LL with
  | (S0, o) :: (S1, t) :: L' =>
    if (N.eqb o 1 && N.leb 2 t)%bool then match parseTopS L' with Some Tk => Some (t :: Tk) | None => None end else None
  | _ => None
  end.
Definition shortLL (LL : list run) : bool := (N.of_nat (length LL) <? 1099511627776)%N.
Definition pTk (LL : list run) : list N * list run :=
  if shortLL LL then parseToksS LL else lin3s3_walk.parseToks (Nat.pow 2 40) LL.
Definition pTp (LL : list run) : option (list N) :=
  if shortLL LL then parseTopS LL else lin3s3_ret.parseTop (Nat.pow 2 40) LL.
Definition try_ret2K : rcfg -> option (rcfg * N) :=
fun c : rcfg =>
let (p, l) := c in
let (p0, s) := p in
let (q, LL) := p0 in
match q with
| C =>
    match s with
    | 0 => None
    | 1 =>
        match l with
        | (0, a) :: Rr =>
            if (2 <=? a)%N
            then
             match pTp LL with
             | Some Tk => Some (C, lin3s2_level0.LL0, 1, lin3s2_level0.preB ++ lin3s3_ret.retV Tk (lin3s2_level0.pushm 0 (a - 2) Rr), 0%N)
             | None => None
             end
            else None
        | _ => None
        end
    end
| _ => None
end.
Definition try_walkN2K : rcfg -> option (rcfg * N) :=
fun c : rcfg =>
let (p, l) := c in
let (p0, s) := p in
let (q, LL) := p0 in
match q with
| C =>
    match s with
    | 0 => None
    | 1 =>
        match l with
        | (0, a) :: Rr =>
            if (2 <=? a)%N
            then
             let (Tk, Lr) := pTk LL in
             match Tk with
             | [] => None
             | _ :: _ => Some (C, Lr, 1, lin3s2_level0.pushm 0 2 (lin3s3_ret.retV Tk (lin3s2_level0.pushm 0 (a - 2) Rr)), 0%N)
             end
            else None
        | _ => None
        end
    end
| _ => None
end.
Definition walkSK : lscfg -> option (lscfg * N) :=
fun sc : lscfg =>
let (s, ZL) := sc in
let (c, Z) := s in
let (p, l) := c in
let (p0, s0) := p in
let (q, LL) := p0 in
match q with
| C =>
    match s0 with
    | 0 => None
    | 1 =>
        match l with
        | (0, a) :: Rr =>
            if (2 <=? a)%N
            then
             match pTk LL with
             | (Tk1, [] as Lr1) =>
                 match ZL with
                 | LTok b m :: ZL1 =>
                     if 1 <=? m
                     then
                      let
                      '(Tk2, Lr2, ZL2) := match ZL1 with
                                          | LRuns L2 :: ZL2 => let '(T2, R2) := pTk L2 in (T2, R2, ZL2)
                                          | _ => ([], [], ZL1)
                                          end in
                       Some (C, Lr2, 1, lin3s2_level0.pushm 0 2 (lin3s3_ret.retV Tk2 []), TReg (b + m - 1) m :: map TRun (lin3s3_ret.retV Tk1 (lin3s2_level0.pushm 0 (a - 2) Rr)) ++ Z, ZL2, 0%N)
                     else None
                 | _ => match Tk1 with
                        | [] => None
                        | _ :: _ => Some (C, Lr1, 1, lin3s2_level0.pushm 0 2 (lin3s3_ret.retV Tk1 (lin3s2_level0.pushm 0 (a - 2) Rr)), Z, ZL, 0%N)
                        end
                 end
             | (Tk1, (_ :: _) as Lr1) => match Tk1 with
                                         | [] => None
                                         | _ :: _ => Some (C, Lr1, 1, lin3s2_level0.pushm 0 2 (lin3s3_ret.retV Tk1 (lin3s2_level0.pushm 0 (a - 2) Rr)), Z, ZL, 0%N)
                                         end
             end
            else None
        | _ => None
        end
    end
| _ => None
end.
Definition retNK : lscfg -> option (lscfg * N) :=
fun x : lscfg =>
let (s, l) := x in
let (r, Z) := s in
let (p, l0) := r in
let (p0, s0) := p in
let (q, LL) := p0 in
match q with
| C =>
    match s0 with
    | 0 => None
    | 1 =>
        match l0 with
        | (0, a) :: Rr =>
            match l with
            | [LTok b m; LRuns L2] =>
                if (2 <=? a)%N && (1 <=? m)
                then
                 match pTk LL with
                 | (Tk1, []) =>
                     match pTp L2 with
                     | Some Tk2 =>
                         Some
                           (C, lin3s2_level0.LL0, 1, lin3s2_level0.preB ++ lin3s3_ret.retV Tk2 [], TReg (b + m - 1) m :: map TRun (lin3s3_ret.retV Tk1 (lin3s2_level0.pushm 0 (a - 2) Rr)) ++ Z, [],
                            0%N)
                     | None => None
                     end
                 | (Tk1, _ :: _) => None
                 end
                else None
            | LTok b m :: LRuns L2 :: _ :: _ => None
            | [LTok b m] | LTok b m :: LTok _ _ :: _ => None
            | _ => None
            end
        | _ => None
        end
    end
| _ => None
end.
Definition locTabK : list (nat * mac) :=
([(0, try_ret2K); (2, try_walkN2K); (3, lin3e4_loc.gV (try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) lin3e4_loc.childG);
 (4, lin3e4_loc.gV try_bcovf_v lin3e4_loc.bcovfG); (5, lin3e4_loc.gV lin3s13_reent.try_reent_v13 lin3e4_loc.reentG); (6, lin3e4_loc.gV lin3s13_konst.try_beven_v13 lin3e4_loc.bevenG);
 (8, lin3e4_loc.gV try_death3_v lin3e4_loc.deathG); (9, lin3e4_loc.gV lin3s13_reent.try_aend4_vF13 lin3e4_loc.aendG); (10, lin3e4_loc.orM lin3s2_level0.try_L0B lin3s2_level0.try_L0A);
 (11, lin3s2_ax.try_AX); (12, lin3s2_frame.try_frame lin3s2_f1.tbl1); (13, lin3e4_loc.gV lin3s13_konst.try_train_v13 lin3e4_loc.trainG);
 (15, lin3e4_loc.gV lin3s13_fdacc.try_fdesc12_vA lin3e4_loc.fdescG); (18, lin3e4_loc.gV try_iterV_v lin3s11_frame.iterG); (19, lin3e4_loc.ifM lin3e4_loc.identG lin3s4_ident.try_ident);
 (20, lin3e4_loc.ifM lin3e4_loc.sweepG lin3s12_sweep.try_sweep3F); (26, lin3e4_loc.gV try_win_v lin3e4_loc.winG); (27, lin3e4_loc.ifM lin3e4_loc.locG lin3e4_loc.locCore);
 (99, lin3e4_loc.gV (fun (v : lmv) (_ : rcfg) => try_jump9_v v) lin3e4_loc.jumpG)])%nat.
Definition wlK : nat -> lin3s14_lmove.lsmac :=
fun j : nat => liftS (scout1_wlift.liftW (lin3e4_memo.lookM j locTabK)).
Definition wlvK : lmv -> nat -> lin3s14_lmove.lsmac :=
fun (v : lmv) (j : nat) => if bigDg v then noneL else wlK j.
Definition ms39FK : list mac :=
[try_ret2K; lin3s3_vdesc.try_vdesc; try_walkN2K; lin3s9_child.try_child10; lin3m3_ovf.try_bcovf; lin3m3_reent.try_reent; lin3m3_beven.try_beven; lin3s9_chain.try_chain9V;
 lin3s6_kd.try_death3; lin3s4_aend.try_aend4; lin3s2_level0.try_L0; lin3s2_ax.try_AX; lin3s2_frame.try_frame lin3s2_f1.tbl1; lin3s2_train.try_train; lin3s4_traing.try_traing; lin3s9_flev.try_fdesc13;
 lin3s3_contact.try_contact; lin3s4_contact0.try_contact0; lin3s6_guard.try_iterV; lin3s4_guard.try_identG; lin3s12_sweep.try_sweep3F; lin3s8_absorb.try_absorb8; lin3s5_resume.try_resume1;
 lin3s5_vdesc.try_vdesc2; lin3s6_dd.try_ddj; lin3r3_macro.try_junc; lin3r4_win.try_win; lin3r4_loc.try_loc].
Definition msPre48K : lmv -> list mac :=
fun v : lmv =>
[try_ret2K; try_vdesc_v v; try_walkN2K; try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC v; try_bcovf_v v; lin3s13_reent.try_reent_v13 v;
 lin3s13_konst.try_beven_v13 v; try_chain9V_v v; try_death3_v v; lin3s13_reent.try_aend4_vF13 v; lin3s2_level0.try_L0; lin3s2_ax.try_AX; lin3s2_frame.try_frame lin3s2_f1.tbl1;
 lin3s13_konst.try_train_v13 v; lin3s13_konst.try_traing_v13 v; lin3s13_fdacc.try_fdesc13_vA v; try_contact_v v; try_contact0_v v; try_iterV_v v; lin3s4_guard.try_identG; lin3s12_sweep.try_sweep3F;
 lin3s11_abs.try_absorb8F_w lin3s5_absorb.fuA lin3s5_absorb.fuL v].
Definition ms48K : lmv -> list mac :=
fun v : lmv => msPre48K v ++ lin3s13_resume.try_resume13 v :: lin3s13_resume.msPost v.
Definition moveG4K : (lmv -> bool) -> rcfg -> option (nat * (rcfg * N)) :=
fun (g : lmv -> bool) (c : rcfg) =>
match mklmv c with
| Some v => if g v then None else match firstM (ms48K v) 0 c with
                                  | Some r => Some r
                                  | None => match move9_v v c with
                                            | Some r => Some (99, r)
                                            | None => None
                                            end
                                  end
| None => moveL ms39FK c
end.
Definition moveSLAK : N -> scfg -> option (nat * (scfg * N)) :=
fun (lim : N) (sc : scfg) =>
match sc with
| (c, []) => match moveG4K (lin3s13_ms48.guardLA lim) c with
             | Some (j, (c', k)) => Some (j, (c', [], k))
             | None => None
             end
| (c, (_ :: _) as Z) =>
    if lin3s11_sim.smallZ Z
    then match moveG4K (lin3s13_ms48.guardLA lim) (appR c (matI Z)) with
         | Some (j, (c', k)) => Some (j, (c', [], k))
         | None => None
         end
    else lin3s11_sim.firstS lin3s11_sim.msS 200 sc
end.
Definition lmacsK : list (nat * lin3s14_lmove.lsmac) :=
([(301, walkSK); (302, lin3s14_lmove.m9L); (303, lin3s14_lmove.locL); (308, lin3s14_fb.m9fbL)])%nat.
Definition moveL14K : N -> lscfg -> option (nat * (lscfg * N)) :=
fun (lim : N) (x : lscfg) =>
match x with
| (sc, []) =>
    match moveSLAK lim sc with
    | Some (j, (sc', k)) => Some (j, (sc', [], k))
    | None => match fdescL sc with
              | Some r => Some (300, r)
              | None => match lin3s14_chain.chainU sc with
                        | Some (sc', k) => Some (307, (sc', [], k))
                        | None => None
                        end
              end
    end
| (sc, LRuns _ :: _) | (sc, LTok _ 0 :: _) => match lin3s14_lmove.unfoldL x with
                                              | Some r => Some (304, r)
                                              | None => None
                                              end
| (sc, LTok _ (S _) :: _) =>
    match firstLS lmacsK x with
    | Some r => Some r
    | None => let '(_, LL, _, _, _, _) := x in if lenGe 24 LL then None else match lin3s14_lmove.unfoldL x with
                                                                             | Some r => Some (306, r)
                                                                             | None => None
                                                                             end
    end
end.
Definition msRnK : list (nat * lin3s14_lmove.lsmac) :=
([(402, walkSK); (417, liftS lin3s14_chain.chainU); (420, liftS lin3s14_rsweep.sweepR); (427, lin3s14_rfdesc.locB); (498, liftS fbS)])%nat.
Definition msRK : list (nat * lin3s14_lmove.lsmac) :=
([(402, walkSK); (403, liftS lin3s14_rmac2.try_child10_s); (404, liftS lin3s14_rmac1.try_bcovf_s); (407, liftS lin3s11_chain.try_chainS); (417, liftS lin3s14_chain.chainU);
 (408, liftS lin3s14_rmac1.try_death3_s); (415, liftS lin3s14_rfdesc.try_fdesc13_s); (416, liftS lin3s14_rmac1.try_contact_s); (418, liftS lin3s11_frame.try_iterV_s);
 (420, liftS lin3s14_rsweep.sweepR); (421, liftS lin3s14_rmac1.try_absorb_s); (422, liftS lin3s14_rmac2.try_resume13_s); (424, liftS lin3s11_frame.try_ddj_s); (426, liftS lin3s14_rmac1.try_win_s);
 (427, locR); (499, liftS lin3s14_rmac2.try_m9_s)])%nat.
Definition moveL15K : N -> lscfg -> option (nat * (lscfg * N)) :=
fun (lim : N) (x : lscfg) =>
let (s, l) := x in
let (c, Z) := s in
match l with
| [] =>
    if match Z with
       | [] => true
       | _ :: _ => lin3s11_sim.smallZ Z
       end
    then moveL14K lim x
    else
     match lin3s11_frame.mklmvS c with
     | Some v => if lin3s13_ms48.guardLA lim v then match lin3s14_rfdesc.fdescRN x with
                                                    | Some r => Some (300, r)
                                                    | None => None
                                                    end else firstLS msRK x
     | None => firstLS msRnK x
     end
| _ :: _ => moveL14K lim x
end.
Definition lmacs16K : list (nat * lin3s14_lmove.lsmac) :=
([(301, walkSK); (330, lin3s15_lift.fdescLR); (331, lin3s15_lift.childLR); (332, lin3s15_lift.m9LR); (302, lin3s14_lmove.m9L); (333, lin3s14_rfdesc.locB); (303, lin3s14_lmove.locL);
 (334, lin3s15_lift.fbLR); (308, lin3s14_fb.m9fbL)])%nat.
Definition moveL16K : N -> lscfg -> option (nat * (lscfg * N)) :=
fun (lim : N) '((c, _, ZL) as x) =>
if isBigCH c
then match lin3s15_lift.childLR x with
     | Some r => Some (335, r)
     | None => moveL15K lim x
     end
else match ZL with
     | LTok _ (S _) :: _ => match firstLS lmacs16K x with
                            | Some r => Some r
                            | None => moveL15K lim x
                            end
     | _ => moveL15K lim x
     end.
Definition msSafeK : list (nat * lin3s14_lmove.lsmac) :=
([(402, walkSK); (417, liftS lin3s14_chain.chainU); (420, liftS lin3s14_rsweep.sweepR); (427, lin3s14_rfdesc.locB)])%nat.
Definition msR17K : list (nat * lin3s14_lmove.lsmac) :=
([(402, walkSK); (403, liftS lin3s14_rmac2.try_child10_s); (404, liftS lin3s14_rmac1.try_bcovf_s); (407, liftS lin3s11_chain.try_chainS); (417, liftS lin3s14_chain.chainU);
 (408, liftS lin3s14_rmac1.try_death3_s); (415, liftS lin3s14_rfdesc.try_fdesc13_s); (416, liftS lin3s14_rmac1.try_contact_s); (418, liftS lin3s11_frame.try_iterV_s);
 (420, liftS lin3s14_rsweep.sweepR); (421, liftS lin3s14_rmac1.try_absorb_s); (437, liftS lin3r17_abs.try_absorbS); (436, liftS lin3s16_abs.absS); (422, liftS lin3s14_rmac2.try_resume13_s);
 (424, liftS lin3s11_frame.try_ddj_s); (426, liftS lin3s14_rmac1.try_win_s); (427, locR); (499, liftS lin3s14_rmac2.try_m9_s)])%nat.
Definition pre17K : N -> lscfg -> option (nat * (lscfg * N)) :=
fun (lim : N) (x : lscfg) =>
let (s, l) := x in
let (c, Z) := s in
match l with
| [] =>
    if isBigCH c
    then None
    else
     if match Z with
        | [] => true
        | _ :: _ => lin3s11_sim.smallZ Z
        end
     then None
     else match lin3s11_frame.mklmvS c with
          | Some v => if lin3s13_ms48.guardLA lim v then None else firstLS msR17K x
          | None => None
          end
| _ :: _ => None
end.
Definition moveL17K : N -> lscfg -> option (nat * (lscfg * N)) :=
fun (lim : N) (x : lscfg) =>
match (if hasLeftNode x then deathB x else None) with
| Some r => Some (338, r)
| None =>
    if danger x
    then firstLS msSafeK x
    else
     match lin3s16_ctrain.childLRT 4 x with
     | Some r => Some (336, r)
     | None =>
         match pre17K lim x with
         | Some r => Some r
         | None => match moveL16K lim x with
                   | Some r => Some r
                   | None => match lin3s16_abs.peelL x with
                             | Some r => Some (340, r)
                             | None => None
                             end
                   end
         end
     end
end.
Definition pre19K : lscfg -> option (nat * (lscfg * N)) :=
fun x : lscfg =>
let (s, l) := x in
let (c, Z) := s in
match l with
| [] =>
    if match Z with
       | [] => true
       | _ :: _ => lin3s11_sim.smallZ Z
       end
    then None
    else match lin3s11_frame.mklmvS c with
         | Some v => if lin3s11_sim.bigFD v || lin3s12_sim.bigCH v then None else firstLS msR17K x
         | None => None
         end
| _ :: _ => None
end.
Definition tail20K : N -> lscfg -> option (nat * (lscfg * N)) :=
fun (lim : N) (x : lscfg) => match moveL17K lim x with
                             | Some r => Some r
                             | None => match pre19K x with
                                       | Some (j, r) => Some (3000 + j, r)
                                       | None => None
                                       end
                             end.
Definition msN25K : list (nat * lin3s14_lmove.lsmac) :=
([(600, wlK 0); (402, walkSK); (610, wlK 10); (611, wlK 11); (612, wlK 12); (619, wl19); (420, liftS lin3s14_rsweep.sweepR); (427, lin3s14_rfdesc.locB); (498, liftS fbE); (417, liftS chainUs)])%nat.
Definition msBigK : list (nat * lin3s14_lmove.lsmac) :=
([(402, walkSK); (404, liftS lin3s14_rmac1.try_bcovf_s); (407, liftS lin3s11_chain.try_chainS); (408, liftS lin3s14_rmac1.try_death3_s); (415, liftS lin3s14_rfdesc.try_fdesc13_s);
 (416, liftS lin3s14_rmac1.try_contact_s); (418, liftS lin3s11_frame.try_iterV_s); (420, liftS lin3s14_rsweep.sweepR); (421, liftS lin3s14_rmac1.try_absorb_s); (437, liftS lin3r17_abs.try_absorbS);
 (436, liftS lin3s16_abs.absS); (422, liftS lin3s14_rmac2.try_resume13_s); (424, liftS lin3s11_frame.try_ddj_s); (426, liftS lin3s14_rmac1.try_win_s); (427, locR); (499, liftS lin3s14_rmac2.try_m9_s)])%nat.
Definition msAK : lmv -> list (nat * lin3s14_lmove.lsmac) :=
fun v : lmv =>
[(600, wlK 0); (402, walkSK); (403, liftS (liftVv v (try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) lin3s14_rmac2.childG));
 (404, liftS (liftVv v try_bcovf_v lin3s14_rmac1.bcovfG)); (605, wlvK v 5); (606, wlvK v 6); (407, liftS (chainSv v)); (417, if lin3s14_rmac2.rlen 16 (vR v) then noneL else liftS lin3s14_chain.chainU);
 (408, liftS (liftVv v try_death3_v lin3s14_rmac1.deathG)); (609, wlvK v 9); (610, wlK 10); (611, wlK 11); (612, wlK 12); (613, wlvK v 13);
 (415, liftS (liftVv v lin3s13_fdacc.try_fdesc13_vA lin3s14_rfdesc.len3)); (416, liftS (liftVv v try_contact_v lin3s14_rmac1.contactG)); (418, liftS (liftVv v try_iterV_v lin3s11_frame.iterG));
 (619, wl19); (420, liftS lin3s14_rsweep.sweepR)].
Definition dispVK : lmv -> lscfg -> option (nat * (lscfg * N)) :=
fun (v : lmv) (x : lscfg) =>
match firstLz (msAK v) x with
| Some r => Some r
| None => if absFF v then firstLz (msC v) x else match firstLz (msB v) x with
                                                 | Some r => Some r
                                                 | None => firstLz (msC v) x
                                                 end
end.
Definition pre26zK : option lmv -> N -> lscfg -> option (nat * (lscfg * N)) :=
fun (ov : option lmv) (lim : N) (x : lscfg) =>
let (s, l) := x in
let (_, Z) := s in
match l with
| [] =>
    if isBigCHP ov
    then None
    else if match Z with
            | [] => true
            | _ :: _ => lin3s11_sim.smallZ Z
            end then None else match ov with
                               | Some v => if lin3s13_ms48.guardLA lim v then None else dispVK v x
                               | None => None
                               end
| _ :: _ => None
end.
Definition front26K : option lmv -> N -> lscfg -> option (nat * (lscfg * N)) :=
fun (ov : option lmv) (lim : N) (x : lscfg) =>
match vdescS x with
| Some r => Some (341, r)
| None =>
    let pg := pg21P ov x in
    match (if pg then placeMoveSC x else None) with
    | Some (y, k) => Some (ixF 5 k, (y, 0%N))
    | None =>
        match (if cg21P ov x then crossMoveG x else None) with
        | Some (y, k) => Some (ixF 1 k, (y, 0%N))
        | None =>
            match (if pg then placeMoveC x else None) with
            | Some (y, k) => Some (ixF 2 k, (y, 0%N))
            | None =>
                match (if hasLeftNode x then deathB x else None) with
                | Some r => Some (338, r)
                | None => if dangerP ov x then None else match childLRTP ov 4 x with
                                                         | Some r => Some (336, r)
                                                         | None => pre26zK ov lim x
                                                         end
                end
            end
        end
    end
end.
Definition lmBranchK : N -> lscfg -> option (nat * (lscfg * N)) :=
fun (lim : N) (x : lscfg) =>
let ov := lin3s11_frame.mklmvS (cfgOf x) in
if noLMP ov x
then match firstLz msN25K x with
     | Some r => Some r
     | None => match lin3s16_abs.peelL x with
               | Some r => Some (340, r)
               | None => if bigEx x then None else tail20K lim x
               end
     end
else
 match liftS juncS x with
 | Some r => Some (425, r)
 | None => match (if bigFEP ov x then firstLz msBigK x else None) with
           | Some r => Some r
           | None => match front26K ov lim x with
                     | Some r => Some r
                     | None => tail20K lim x
                     end
           end
 end.
Definition moveL23pK : N -> lscfg -> option (nat * (lscfg * N)) :=
fun (lim : N) (x : lscfg) =>
match retNK x with
| Some r => Some (628, r)
| None => match peelV x with
          | Some r => Some (340, r)
          | None => match peelSw x with
                    | Some r => Some (340, r)
                    | None => lmBranchK lim x
                    end
          end
end.
Definition moveL26K : N -> lscfg -> option (nat * (lscfg * N)) :=
fun (lim : N) (x : lscfg) => match peelA x with
                             | Some r => Some (340, r)
                             | None => match moveL23pK lim x with
                                       | Some (j, (y, k)) => Some (j, (foldL foldMin y, k))
                                       | None => None
                                       end
                             end.
Lemma parseToksS_eq : forall fu LL, length LL <= fu -> lin3s3_walk.parseToks fu LL = parseToksS LL.
Proof.
  induction fu as [|f IH]; intros LL H.
  - destruct LL; [reflexivity|cbn [length] in H; lia].
  - destruct LL as [|[[] o] [|[[] t] L']]; try reflexivity.
    cbn [lin3s3_walk.parseToks parseToksS]. rewrite IH by (cbn [length] in H; lia). reflexivity.
Qed.
Lemma parseTopS_eq : forall fu LL, length LL <= fu -> lin3s3_ret.parseTop fu LL = parseTopS LL.
Proof.
  induction fu as [|f IH]; intros LL H.
  - destruct LL; [reflexivity|cbn [length] in H; lia].
  - destruct LL as [|[[] o] [|[[] t] L']]; try reflexivity.
    cbn [lin3s3_ret.parseTop parseTopS]. rewrite IH by (cbn [length] in H; lia). reflexivity.
Qed.
Lemma bigF_def : Nat.pow 2 40 = lin3s4_ret2.bigF.
Proof. unfold lin3s4_ret2.bigF. reflexivity. Qed.
Lemma shortLL_le LL : shortLL LL = true -> length LL <= Nat.pow 2 40.
Proof.
  unfold shortLL. intro H. apply N.ltb_lt in H.
  assert (E : N.of_nat (Nat.pow 2 40) = 1099511627776%N) by (rewrite Nat2N.inj_pow; reflexivity).
  revert H E. generalize (Nat.pow 2 40). generalize (length LL). clear. intros a b H E. lia.
Qed.
Lemma pTk_eq LL : pTk LL = lin3s3_walk.parseToks lin3s4_ret2.bigF LL.
Proof.
  unfold pTk. rewrite <- bigF_def. destruct (shortLL LL) eqn:E; [|reflexivity]. symmetry. apply parseToksS_eq, shortLL_le, E.
Qed.
Lemma pTp_eq LL : pTp LL = lin3s3_ret.parseTop lin3s4_ret2.bigF LL.
Proof.
  unfold pTp. rewrite <- bigF_def. destruct (shortLL LL) eqn:E; [|reflexivity]. symmetry. apply parseTopS_eq, shortLL_le, E.
Qed.
Ltac dvars := repeat (cbv beta iota; match goal with |- context [match ?v with _ => _ end] => is_var v; destruct v end).
Lemma try_ret2K_eq c : try_ret2K c = lin3s4_ret2.try_ret2 c.
Proof. unfold try_ret2K, lin3s4_ret2.try_ret2. dvars; rewrite ?pTp_eq; reflexivity. Qed.
Lemma try_walkN2K_eq c : try_walkN2K c = lin3s4_ret2.try_walkN2 c.
Proof. unfold try_walkN2K, lin3s4_ret2.try_walkN2. dvars; rewrite ?pTk_eq; reflexivity. Qed.
Lemma walkSK_eq x : walkSK x = lin3s14_lmove.walkS x.
Proof. unfold walkSK, lin3s14_lmove.walkS. dvars; rewrite ?pTk_eq; reflexivity. Qed.
Lemma retNK_eq x : retNK x = retN x.
Proof. unfold retNK, retN. dvars; rewrite ?pTk_eq, ?pTp_eq; reflexivity. Qed.
Definition Rm (f g : mac) : Prop := forall c, f c = g c.
Definition Rl (p q : nat * lin3s14_lmove.lsmac) : Prop := fst p = fst q /\ forall x, snd p x = snd q x.
Definition Rt (p q : nat * mac) : Prop := fst p = fst q /\ forall x, snd p x = snd q x.
Lemma Rm_refl f : Rm f f. Proof. intro; reflexivity. Qed.
Lemma Rl_refl p : Rl p p. Proof. split; [reflexivity|intro; reflexivity]. Qed.
Lemma Rt_refl p : Rt p p. Proof. split; [reflexivity|intro; reflexivity]. Qed.
Lemma F2_refl {A} (R : A -> A -> Prop) (HR : forall a, R a a) l : Forall2 R l l.
Proof. induction l; constructor; auto. Qed.
Lemma firstM_ext ms ms' : Forall2 Rm ms ms' -> forall i c, firstM ms i c = firstM ms' i c.
Proof. induction 1 as [|f g ms ms' H _ IH]; intros i c; [reflexivity|]. cbn [firstM]. rewrite (H c), IH. reflexivity. Qed.
Lemma firstLS_ext ms ms' : Forall2 Rl ms ms' -> forall x, firstLS ms x = firstLS ms' x.
Proof.
  induction 1 as [|[i f] [j g] ms ms' [H1 H2] _ IH]; intro x; [reflexivity|]. cbn [fst snd] in *. subst j.
  unfold firstLS in *. cbn [fold_right]. rewrite (H2 x), IH. reflexivity.
Qed.
Lemma firstLz_extK ms ms' : Forall2 Rl ms ms' -> forall x, firstLz ms x = firstLz ms' x.
Proof.
  induction 1 as [|[i f] [j g] ms ms' [H1 H2] _ IH]; intro x; [reflexivity|]. cbn [fst snd] in *. subst j.
  cbn [firstLz]. rewrite (H2 x), IH. reflexivity.
Qed.
Lemma lookM_ext t t' : Forall2 Rt t t' -> forall j c, lin3e4_memo.lookM j t c = lin3e4_memo.lookM j t' c.
Proof.
  induction 1 as [|[i f] [j g] ms ms' [H1 H2] _ IH]; intros j0 c; [reflexivity|]. cbn [fst snd] in *. subst j.
  cbn [lin3e4_memo.lookM]. destruct (Nat.eqb i j0); [apply H2|apply IH].
Qed.
Lemma locTabK_eq : Forall2 Rt locTabK lin3e4_memo.locTab.
Proof.
  unfold locTabK, lin3e4_memo.locTab.
  repeat (apply Forall2_cons; [first [apply Rt_refl | split; [reflexivity|first [exact try_ret2K_eq|exact try_walkN2K_eq]]]|]). apply Forall2_nil.
Qed.
Lemma wlK_eq j x : wlK j x = wl j x.
Proof.
  unfold wlK, wl. destruct x as [[c Z] ZL]. apply liftS_ext. unfold scout1_wlift.liftW.
  rewrite (lookM_ext _ _ locTabK_eq j c). reflexivity.
Qed.
Lemma wlvK_eq v j x : wlvK v j x = wlv v j x.
Proof. unfold wlvK, wlv. destruct (bigDg v); [reflexivity|apply wlK_eq]. Qed.
Ltac entM := first [apply Rm_refl | exact try_ret2K_eq | exact try_walkN2K_eq].
Ltac entL := first [apply Rl_refl | split; [reflexivity|first [exact walkSK_eq | intro; apply wlK_eq | intro; apply wlvK_eq]]].
Ltac f2M := repeat (apply Forall2_cons; [entM|]); first [apply Forall2_nil | apply (F2_refl _ Rm_refl)].
Ltac f2L := repeat (apply Forall2_cons; [entL|]); first [apply Forall2_nil | apply (F2_refl _ Rl_refl)].
Lemma ms39FK_eq : Forall2 Rm ms39FK lin3s12_sweep.ms39F.
Proof. unfold ms39FK, lin3s12_sweep.ms39F. f2M. Qed.
Lemma ms48K_eq v : Forall2 Rm (ms48K v) (lin3s13_ms48.ms48 v).
Proof. unfold ms48K, lin3s13_ms48.ms48, msPre48K, lin3s13_ms48.msPre48. cbn [app]. f2M. Qed.
Lemma moveG4K_eq g c : moveG4K g c = lin3s13_ms48.moveG4 g c.
Proof.
  unfold moveG4K, lin3s13_ms48.moveG4. destruct (mklmv c) as [v|].
  - rewrite (firstM_ext _ _ (ms48K_eq v)). reflexivity.
  - unfold moveL. rewrite (firstM_ext _ _ ms39FK_eq). reflexivity.
Qed.
Lemma moveSLAK_eq lim sc : moveSLAK lim sc = lin3s13_ms48.moveSLA lim sc.
Proof. unfold moveSLAK, lin3s13_ms48.moveSLA. destruct sc as [c Z]. destruct Z; rewrite ?moveG4K_eq; reflexivity. Qed.
Lemma lmacsK_eq : Forall2 Rl lmacsK lmacs. Proof. unfold lmacsK, lmacs. f2L. Qed.
Lemma moveL14K_eq lim x : moveL14K lim x = moveL14 lim x.
Proof.
  unfold moveL14K, moveL14. destruct x as [sc ZL]. rewrite (firstLS_ext _ _ lmacsK_eq), moveSLAK_eq. reflexivity.
Qed.
Lemma msRnK_eq : Forall2 Rl msRnK msRn. Proof. unfold msRnK, msRn. f2L. Qed.
Lemma msRK_eq : Forall2 Rl msRK msR. Proof. unfold msRK, msR. f2L. Qed.
Lemma moveL15K_eq lim x : moveL15K lim x = moveL15 lim x.
Proof.
  unfold moveL15K, moveL15. destruct x as [[c Z] ZL].
  rewrite (firstLS_ext _ _ msRnK_eq), (firstLS_ext _ _ msRK_eq), !moveL14K_eq. reflexivity.
Qed.
Lemma lmacs16K_eq : Forall2 Rl lmacs16K lmacs16. Proof. unfold lmacs16K, lmacs16. f2L. Qed.
Lemma moveL16K_eq lim x : moveL16K lim x = moveL16 lim x.
Proof.
  unfold moveL16K, moveL16. destruct x as [[c Z] ZL].
  rewrite (firstLS_ext _ _ lmacs16K_eq), !moveL15K_eq. reflexivity.
Qed.
Lemma msSafeK_eq : Forall2 Rl msSafeK msSafe. Proof. unfold msSafeK, msSafe. f2L. Qed.
Lemma msR17K_eq : Forall2 Rl msR17K msR17. Proof. unfold msR17K, msR17. f2L. Qed.
Lemma pre17K_eq lim x : pre17K lim x = pre17 lim x.
Proof. unfold pre17K, pre17. destruct x as [[c Z] ZL]. rewrite (firstLS_ext _ _ msR17K_eq). reflexivity. Qed.
Lemma moveL17K_eq lim x : moveL17K lim x = moveL17 lim x.
Proof.
  unfold moveL17K, moveL17. rewrite (firstLS_ext _ _ msSafeK_eq), pre17K_eq, moveL16K_eq. reflexivity.
Qed.
Lemma pre19K_eq x : pre19K x = pre19 x.
Proof. unfold pre19K, pre19. destruct x as [[c Z] ZL]. rewrite (firstLS_ext _ _ msR17K_eq). reflexivity. Qed.
Lemma tail20K_eq lim x : tail20K lim x = tail20 lim x.
Proof. unfold tail20K, tail20. rewrite moveL17K_eq, pre19K_eq. reflexivity. Qed.
Lemma msN25K_eq : Forall2 Rl msN25K msN25. Proof. unfold msN25K, msN25. f2L. Qed.
Lemma msBigK_eq : Forall2 Rl msBigK msBig. Proof. unfold msBigK, msBig. f2L. Qed.
Lemma msAK_eq v : Forall2 Rl (msAK v) (msA v). Proof. unfold msAK, msA. f2L. Qed.
Lemma dispVK_eq v x : dispVK v x = dispV v x.
Proof. unfold dispVK, dispV. rewrite (firstLz_extK _ _ (msAK_eq v)). reflexivity. Qed.
Lemma pre26zK_eq ov lim x : pre26zK ov lim x = pre26z ov lim x.
Proof.
  unfold pre26zK, pre26z. destruct x as [[c Z] ZL]. destruct ZL; [|reflexivity]. destruct ov as [v|]; [|reflexivity].
  rewrite dispVK_eq. reflexivity.
Qed.
Lemma front26K_eq ov lim x : front26K ov lim x = front26 ov lim x.
Proof. unfold front26K, front26. rewrite pre26zK_eq. reflexivity. Qed.
Lemma lmBranchK_eq lim x : lmBranchK lim x = lmBranch lim x.
Proof.
  unfold lmBranchK, lmBranch. cbv zeta.
  rewrite (firstLz_extK _ _ msN25K_eq), (firstLz_extK _ _ msBigK_eq), !tail20K_eq, front26K_eq. reflexivity.
Qed.
Lemma moveL23pK_eq lim x : moveL23pK lim x = moveL23p lim x.
Proof. unfold moveL23pK, moveL23p. rewrite retNK_eq, lmBranchK_eq. reflexivity. Qed.
Theorem moveL26K_eq lim x : moveL26K lim x = moveL26 lim x.
Proof. unfold moveL26K, moveL26. rewrite moveL23pK_eq. reflexivity. Qed.
Theorem moveL26K_sound lim x j y k : moveL26K lim x = Some (j, (y, k)) -> LB (sdenL x) (sdenL y) k.
Proof. rewrite moveL26K_eq. apply moveL26_sound. Qed.
