(* lin3ya4_genp, by hand (stage lin3ya4): THE CHILD PRODUCT OVER ANY PASSING ROWS (lin3ya4_gen): KidRowsG = a rows list that passes (lin3ya8_z_xu8_entry.Pass, e.g. pass_plain and pass_carry of the same file) and is walked by the child (RowsG).
   gen_level / gen_product : the same stop, root and row two as lin3ya4_prop.child_level / child_product.   gen_short : the root behind the shorter child.
   NOT here: a TEST for Spent rows, i.e. RowsG for lin3xu0_state.rowsV: missing are the child's links over a Spent row (lin3xs6_z_v23_rowt.rowsLink4 at the child's floor low10R) and its top guard (tenGuard1).  No level, no step bound. *)
From BusyCoq Require BB62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require lin3ya0_width lin3ya4_prop lin3ya4_short lin3ya8_z_xs4_kid lin3ya8_z_xs9_kid lin3xs4_kid lin3ya8_z_xu8_entry lin3xs6_z_x32_frame lin3e786_test lin3e671_law lin3i22_rear lin3v05_end lin3exk_law lin3exk_root lin3ya8_z_xu3_back lin3xe4_law lin3e696_law.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3ya4_gen.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Notation none := lin3ya4_prop.none.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation lineStep := lin3ya8_z_xs4_kid.lineStep.
Definition KidRowsG n0 z la lb mg fr : Prop := lin3e786_test.secondOK (level (S n0))=true /\
 forall hh cb,lin3xs4_kid.sizes (S n0) hh cb -> exists fo ws yhi,RowsG la lb (S n0) z hh cb mg fr fo yhi ws /\ lin3ya8_z_xu8_entry.Pass n0 z ws.
Theorem gen_level n0 z fi hh cb la lb mg fr (src:Q*tape) : let n:=S n0 in let k:=level n in k=z+7 -> k mod 4=0 -> 1<=z ->
 lin3ya4_prop.StopK n fi hh cb -> lin3ya4_prop.HeadK n fi la lb mg fr -> KidRowsG n0 z la lb mg fr -> c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> lineStep n z src.
Proof.
 intros n k Kz K4 Z1 (S1 & S2 & S3) Hd (Ok & Rows) Start Nx. assert (K:7<=k) by lia.
 assert (Fin:forall TD rc,lin3xs4_kid.sizes n hh cb -> rc<=6*upperP k+18 -> SiteG n TD -> lin3xs6_z_w37_chain.childHeadX la lb n TD hh rc cb mg fr -> lineStep n z src).
 { intros TD rc Sz Rc Site H. destruct (Rows hh cb Sz) as (fo & ws & yhi & Rw & Ps).
   destruct (gen_step la lb n0 z TD hh rc cb mg fr fo ws yhi src Kz K4 Z1 (proj2 (proj1 Sz)) Rc (proj2 Sz) Site H Rw Ps Start Nx) as (d & R & O & Ho).
   exists d. split;[exact R|]. unfold lin3xs6_z_x32_frame.lineEntry. do 5 eexists. split;[exact O|exact Ho]. }
 destruct Hd as [(RC & Sg & H)|[(Od & Ca & Og & En & H)|(Fb & Fi & H)]].
 - destruct (S1 RC Sg) as (Sz & TD & Law & Stop). destruct (H TD hh cb Sz Stop) as (rc & Rc & H'). refine (Fin TD rc Sz _ (site_plain n TD K Ok RC Law) H'). fold n k in Rc. clear -Rc. lia.
 - destruct (S2 Od Ca Og) as (Sz & TD & Law & Stop). destruct (H TD hh cb Sz Stop) as (rc & Rc & H'). exact (Fin TD rc Sz Rc (site_occ n TD K Ok En Law) H').
 - destruct (S3 Fb Fi) as (Sz & TD & Law & Stop). destruct (H TD hh cb Sz Stop) as (rc & Rc & H'). refine (Fin TD rc Sz _ (site_plain n TD K Ok (or_introl Fi) Law) H'). fold n k in Rc. clear -Rc. lia.
Qed.
Theorem gen_product n0 z fi hh cb fr mg fr3 (src:Q*tape) : let n:=S n0 in let k:=level n in k=z+7 -> k mod 4=0 -> 1<=z ->
 lin3ya4_prop.StopK n fi hh cb -> lin3ya4_prop.RootKid n fi fr -> lin3ya4_prop.TwoKid n mg fr3 -> KidRowsG n0 z none none mg fr3 -> c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> lineStep n z src.
Proof.
 intros n k Kz K4 Z1 Stp Ro Two Rw Start Nx. exact (gen_level n0 z fi hh cb none none mg fr3 src Kz K4 Z1 Stp (lin3ya4_prop.head_split n z fi fr mg fr3 Kz Ro (Two fr)) Rw Start Nx).
Qed.
Theorem gen_short n0 z hh cb mg fr3 (src:Q*tape) : let n:=S n0 in let k:=level n in let C:=rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> 12<=C -> C+4<=lastTurn k -> C mod 4=1 -> lin3exk_law.shorted k -> lin3ya4_short.MissK n hh cb -> lin3ya4_prop.TwoKid n mg fr3 -> KidRowsG n0 z none none mg fr3 ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> lineStep n z src.
Proof.
 intros n k C Kz K4 Z1 C12 Cq M Sh (Sz & mode & Law & Stop) Two (Ok & Rows) Start Nx. assert (K:7<=k) by (clear -Kz;lia).
 assert (O:C mod 2=1) by (pose proof (Nat.div_mod C 4 ltac:(lia));symmetry;apply (Nat.mod_unique _ 2 (2*(C/4)));lia).
 destruct (Rows hh cb Sz) as (fo & ws & yhi & Rw & Ps).
 pose proof (lin3ya4_short.head_missX (lin3exk_root.shortBottom k) n z mode hh cb _ mg fr3 Kz (proj1 Sz) Stop (le_n _) (lin3ya8_z_xu3_back.child_bottom k K M Sh) C12 Cq (Two lin3f27_link.F1)) as Head.
 destruct (gen_step _ _ n0 z _ hh _ cb _ _ fo ws yhi src Kz K4 Z1 (proj2 (proj1 Sz)) (le_n _) (proj2 Sz)
  (site_miss (lin3exk_root.shortBottom k) n mode K Ok O (fun U c A=>lin3exk_root.root_short n U c K O Sh A) Law) Head Rw Ps Start Nx) as (d & R & Ou & Hd).
 exists d. split;[exact R|]. unfold lin3xs6_z_x32_frame.lineEntry. do 5 eexists. split;[exact Ou|exact Hd].
Qed.
End WidthS.
