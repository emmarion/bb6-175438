From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e257_forget lin3e257_measured lin3e259_index lin3e41_tow lin3e437_six lin3e504_hist lin3e525_depth lin3e544_head lin3e548_count lin3e548_cut lin3e549_bounds lin3e549_second lin3e551_gap lin3e551_path lin3e551_read lin3e554_source lin3e556_head lin3e558_idle lin3e570_row lin3e583_call lin3e634_expose lin3e650_root lin3e650_second lin3e668_last lin3e668_law lin3e669_entry lin3e672_lean lin3e673_free lin3e674_root lin3e91_chain lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e41_tow lin3e570_row lin3e672_lean.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e573_order.valueAt lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e257_measured lin3e259_index lin3e437_six lin3e504_hist lin3e544_head lin3e548_cut lin3e554_source lin3e558_idle lin3e668_law lin3e669_entry lin3e91_chain lin3e257_forget lin3e525_depth lin3e548_count lin3e549_bounds lin3e549_second lin3e551_gap lin3e551_read lin3e551_path lin3e556_head lin3e583_call lin3e634_expose lin3e650_root lin3e650_second lin3e668_last lin3e673_free lin3e674_root.
Local Open Scope nat_scope.
Local Opaque rootShape rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Definition tailPhase C := C-S (callDate (finalCall C)).
Definition slots k C :=
 let u:=S (finalCall C) in let v:=launch u in
 snd (atR (lowD k 3) (tailPhase C) (due k v,
       (markerAt 2 v,Z.to_N (normalGap k u),None,None))).
Lemma tail_phase C :
 12<=C -> tailPhase C=C mod 4.
Proof.
 intro L. unfold tailPhase,callDate,finalCall.
 pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound C 4 ltac:(lia)). lia.
Qed.
Lemma third_phase k C :
 12<=C -> C mod 4=3 -> slots k C=expected k (S (finalCall C)).
Proof. intros L H. unfold slots. rewrite tail_phase,H by exact L. reflexivity. Qed.
Definition landed n C R w c :=
 let k:=level n in
 exists z,rootShape k C z /\ rootStock k z /\ visible z=slots k C /\
   onRoot n R C z c /\ List.tl z=w.
Theorem last_walk n C R t c w Tail :
 let k:=level n in let d:=secondD k in let r:=initialUpper k in let m:=finalCall C in
 7<=k -> lin3e548_cut.firstOver k C ->
 callerState n [] d r R m t c -> walks (dP d) (rowIn d r m) t R w Tail ->
 exists dst,c -[tm]->+ dst /\ landed n C Tail w dst.
Proof.
 intros k d r m K F (z & T & B & Free) Path.
 pose proof (no_caller _ _ _ _ _ _ _ B) as Eq.
 unfold d,r in Path. rewrite second_input,<-Eq in Path.
 pose proof (proj2 (final_bounds k C K F)) as L. fold m in L.
 pose proof (proj2 (ceiling_count n (C-1) ltac:(lia) (proj1 F (C-1) ltac:(lia)))) as Room.
 destruct (walk_root k m z R Tail w K T (proj1 F _ (proj1 L)) Path) as (v & A & E & Sh & Stock & Rest).
 destruct (free_walk n _ R (callDate m) z c Tail v (earlier_room n (callDate m) (S (C-1)) ltac:(lia) Room) Free A)
   as (mid & Move & Next).
 set (q:=C-S (callDate m)).
 assert (D:S (callDate m)+q=C) by (unfold q;lia).
 assert (J:S (callDate m) mod 4=0).
 { symmetry. apply (Nat.mod_unique _ _ (3+m));unfold callDate;lia. }
 assert (W:launch (S m)=S (callDate m)) by (unfold launch,callDate;lia).
 rewrite W in Sh.
 destruct (idle_end k (S (callDate m)) q v ltac:(lia) Sh
    (fun i I=>proj1 F i ltac:(lia)) ltac:(unfold callDate in *;lia) Stock) as (y & Y & P & G & V & Left).
 destruct (flat_prefix n (Fb1R (S n)) Tail _ q 0 v y mid
   (earlier_room n (S (callDate m)+q) (S (C-1)) ltac:(lia) Room)
   (route_prior _ _ _ _ _ _ _ _ _ _ (V false 0)) Next) as (dst & Run & Out).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Move Run)|].
 rewrite D in P,G,Out. rewrite E in Y.
 exists y. split;[exact P|]. split;[exact Left|]. split;[|exact (conj Out Y)].
 destruct Rest as (b & Vis & _ & Gap).
 unfold sight in G. rewrite <-W,Vis in G. unfold slots. fold k m. rewrite <-Gap,N2Z.id.
 exact (f_equal (@snd Z _) G).
Qed.
