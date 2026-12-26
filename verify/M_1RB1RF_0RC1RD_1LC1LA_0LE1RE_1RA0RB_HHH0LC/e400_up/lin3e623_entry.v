From BusyCoq Require TM.
From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e525_depth lin3e540_entry lin3e548_count lin3e584_plan lin3e597_height lin3e599_stop lin3e91_chain lin3e93_sweep lin3e607_prefix lin3e606_gate lin3e605_dispatch lin3e606_run lin3e612_entry lin3e612_all lin3e615_edit lin3e227_start.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque requestDate contactHeight altitude p4.
From L3 Require Import lin3e621_route lin3e619_select lin3e525_bridge lin3e91_chain lin3b2_rle lin3e623_plan.
Local Open Scope nat_scope.
Definition threeStart n bare q rho last :=
 let k:=level n in let e:=altitude k 1 in
 exists R v w, snd (exitRear bare q e rho)=den R 0inf /\
 boundedPayment k q v /\ continuation k w /\
 freeAt n (Fb1R (S n)) R (S requestDate) (paidRows v w) last.
Theorem three_entry n bare q gd rho src :
 let k:=level n in
 LevelInv n bare q gd rho src -> inRange k bare q gd ->
 exists dst,src -[tm]->+ dst /\ threeStart n bare q rho dst.
Proof.
 intros k A (H & Cap & Size).
 assert (K:7<=k) by (pose proof (proj1 A);unfold k,level;lia).
 destruct (marked_opening _ _ _ _ _ _ A) as (f & j & c & L & M & P & Seed).
 destruct (three_plan n bare q f j c K Seed H) as (X & z & w & T & V & G).
 pose proof (proj2 (ceiling_count n requestDate (Nat.le_trans _ _ _ (le_S _ _ (le_n 6)) K) X)) as Room.
 set (p:=contactHeight k) in *. set (e:=altitude k 1) in *.
 destruct (marked_run n (Fb1R (S n)) bare q f 0 requestDate true (firstHeight k) (zStart k j)
    true p z c (fun _=>earlier_room n (0+requestDate-1) (S requestDate) ltac:(lia) Room) H T (proj2 Seed))
    as (b & s & Bound & Digit & Run & Money).
 assert (Top:(Z.of_nat b<=p4 (e-3))%Z) by
    exact (Z.le_trans _ _ _ (proj1 (Nat2Z.inj_le _ _) (Nat.le_trans _ _ _ Bound L)) Cap).
 destruct (bounded_route n bare q b requestDate z w s K
    (earlier_room n _ _ (Nat.le_succ_diag_r _) Room) (room_child _ _ _ H) Size Top H Money V)
    as (R & v & last & F & B & Path & Free).
 rewrite Digit,M in F. exists last. split.
 - exact (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ P Run) Path).
 - exists R,v,w. exact (conj F (conj B (conj G Free))).
Qed.
