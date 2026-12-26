From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e34_tr lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e15_cross lin3e27_inv lin3e30_carry lin3e40_cross lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e316_cross lin3e32_lv2 lin3e257_measured lin3e18_geo lin3e323_land lin3e287_single lin3e445_end lin3e464_gap.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition last_zone P ys (g:BinNums.N) :=
 [(gapsOf P ys++[(6*lin3e0_fastphi.LpF P)%N],Some g,(@None BinNums.N))].
Theorem named_terminal ka v xs G r :
 let d:=lowD ka v in let P:=dP d in let ys:=run_to_end P r xs in
 (3<=ka)%nat -> InvLd d (xs,G,None,None) -> Firstd d r xs ->
 last_cap d r (length xs) ->
 valid_writes d ys /\ length ys=S (length xs) /\
 Firstd d (scaleR d r) ys /\
 0<=last ys 0<=AP P /\
 forall X, AscV P X r [lvOf P (xs,G,None,None)] (Z.to_N X) (last_zone P ys (exit_gap P G (last ys 0))).
Proof.
 intros d P ys K H F Fit.
 destruct (bottom_ledger ka v K) as (D & C & A & Land & Gap).
 destruct (floor_gap d xs G D H) as [B HG].
 pose proof (start_wide ka v _ K H) as U.
 destruct (e27_trail_next1 P (dh d) (dc d) (dlam d) (dkap d) (dlo d)
   (AP P) (proj1 (proj2 D)) (CrossG [dcl d] P) (fun _=>I)
   (wide_step d D Land) Gap xs r G U (proj1 F) (proj2 (proj2 F)) (proj1 (proj2 F)) Fit B)
   as (Run & Valid & Len & _).
 change (valid_writes d ys) in Valid. change (length ys=S (length xs)) in Len.
 destruct (trR_hd (KR P) (map gz (gapsOf P xs)) r) as [tl Y]. change (ys=r::tl) in Y.
 assert (Next:Firstd d (scaleR d r) ys).
 { rewrite Y. exact (scaled_first d (xs,G,None,None) r (r::tl,G,None,None) D C H F eq_refl). }
 refine (conj Valid (conj Len (conj Next _))).
 assert (N:0<=last ys 0).
 { pose proof (Forall_last_ne _ 0 ys (proj1 (proj2 Valid)) ltac:(rewrite Y;discriminate)) as L.
   exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 D)))) (proj1 L)). }
 split;[exact (conj N (proj2 (Forall_last_ne _ 0 ys (proj1 (proj2 Valid)) ltac:(rewrite Y;discriminate))))|].
 intro X.
   destruct D as (B0 & _ & (Ok & Rn & E) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pos & _).
   assert (P0:(1<=P)%nat) by exact (Nat.le_trans 1 2 P (le_S _ _ (le_n _)) B0).
   pose proof (ascV_placeG _ _ X _ _ None [] Ok Rn ltac:(lia) P0 Run) as Act.
   cbv zeta in Act. fold P in Act,Pos.
   rewrite map_app in Act. cbn [map] in Act.
   rewrite lin3e11_inv.trR_snoc,lin3e32_lv2.rAt_snoc,<-trR_last,<- (KR_KU _ P0) in Act.
   fold (run_to_end P r xs) in Act. fold ys in Act. destruct (gap_paid P G (last ys 0) Pos HG N) as [Pos1 Pos2].
   exact (Act Pos1 Pos2).
Qed.
