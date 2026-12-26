From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e221_loop lin3e227_start lin3e525_bridge lin3e525_depth lin3e540_entry lin3e548_count lin3e550_first lin3e584_plan lin3e614_tower lin3e615_edit lin3e621_exit lin3e687_plan lin3e687_range lin3e687_row lin3e688_plan lin3e91_chain lin3e93_sweep lin3i14_e606_gate lin3i14_e606_run lin3i14_e607_prefix lin3i14_e612_all lin3i14_e688_plan lin3i14_e688_route lin3r_rules.
From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e525_depth lin3e540_entry lin3e548_count lin3e584_plan lin3e91_chain lin3e93_sweep lin3i14_e607_prefix lin3i14_e606_gate lin3i14_e606_run lin3i14_e612_all lin3e615_edit lin3e227_start.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e597_height.contactHeight altitude p4.
From L3 Require Import lin3e525_bridge lin3e91_chain lin3b2_rle lin3e687_row lin3e687_range lin3e687_plan lin3e621_exit lin3e550_first lin3e688_plan lin3i14_e688_plan lin3i14_e688_route lin3e614_tower lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque dbAt touchDate exitRear duration.
Definition resumedAt n bare q rho t last :=
 let k:=level n in let e:=altitude k (S t) in
 exists R v w x, snd (exitRear bare q e rho)=den R 0inf /\
 exitBand q e v /\ resumeDepth k t w /\ firstPrice k x /\
 S (localAsk t)+2*duration (S (S t))<=x /\
 freeAt n (Fb1R (S n)) R (S (touchDate t)) (paidRows v w) last.
Theorem paid_entry_depth n bare q gd rho src t :
 let k:=level n in
 LevelInv n bare q gd rho src -> t+7<=k -> fitsDepth k t bare q gd ->
 exists dst,src -[tm]->+ dst /\ resumedAt n bare q rho t dst.
Proof.
 intros k A L D. destruct (depth_conditions _ _ _ _ _ D) as [Min Size].
 destruct D as [H [_ Cap]].
 assert (K:7<=k) by lia.
 destruct (marked_opening _ _ _ _ _ _ A) as (f & j & c & U & M & P & Seed).
 destruct (depth_plan n bare q f j c t K L Seed H) as (x & X & Hours & Bound & z & w & T & V & G).
 pose proof (proj2 (ceiling_count n (touchDate t) ltac:(fold k;lia) Bound)) as Room.
 set (p:=dbAt k t) in *. set (e:=altitude k (S t)) in *.
 destruct (marked_run n (Fb1R (S n)) bare q f 0 (touchDate t) true (firstHeight k) (zStart k j)
    true p z c (fun _=>earlier_room n (0+touchDate t-1) (S (touchDate t)) ltac:(lia) Room) H T (proj2 Seed))
    as (b & s & B & Digit & Run & Money).
 assert (Top:(Z.of_nat b<=p4 (e-3))%Z) by
    exact (Z.le_trans _ _ _ (proj1 (Nat2Z.inj_le _ _) (Nat.le_trans _ _ _ B U)) Cap).
 destruct (paid_route t n bare q b (touchDate t) z w s K
    (earlier_room n _ _ (Nat.le_succ_diag_r _) Room) Min Size Top H Money V)
    as (R & v & last & F & Y & Path & Free).
 rewrite Digit,M in F. exists last. split.
 - exact (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ P Run) Path).
 - exists R,v,w,x. exact (conj F (conj Y (conj G (conj X (conj Hours Free))))).
Qed.
